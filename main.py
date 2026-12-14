"""B 站音频提取插件。

指令：
    /提取音频 BV号   提取音频，默认整段发送一条 QQ 语音条
    /提取音频 BV号 [P编号] [始时间 末时间]   提取指定选集和范围

设计约束（按 AstrBot 4.29.1 / 4.19.5 的公共接口编写）：
- 只接受 B 站普通视频的 BV 号，插件会拼成
  https://www.bilibili.com/video/BV号；
- 只走 B 站官方 html5 播放接口（见 bili_api.py），音频统一转成
  16kHz 单声道 WAV；默认整段发送，可在配置里开启按 60 秒切片，始末时间始终可用；
- 语音使用 AstrBot 的 Record 组件：OneBot/NapCat 与 QQ 官方机器人各自会转 silk；
- 不依赖 requests，不修改 AstrBot 核心依赖版本。
"""

from __future__ import annotations

import asyncio
import math
import os
import re
import shutil
import subprocess
import tempfile
import time
import wave
from contextlib import aclosing
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Awaitable, Callable, TypeVar

from astrbot.api import logger
from astrbot.api.event import AstrMessageEvent, MessageChain, filter
from astrbot.api.message_components import File, Plain, Record
from astrbot.api.star import Context, Star

try:  # httpx 由 AstrBot 运行环境提供，缺少时插件会提示依赖缺失
    import httpx
except ImportError:  # pragma: no cover
    httpx = None  # type: ignore[assignment]

try:  # 插件正常以包的形式加载
    from . import bili_api as _bili_api
except ImportError:  # pragma: no cover - 脚本方式运行时退化为没有官方接口
    try:
        import bili_api as _bili_api  # type: ignore[no-redef]
    except ImportError:
        _bili_api = None  # type: ignore[assignment]

DIRECT_API_AVAILABLE = _bili_api is not None and httpx is not None

PLUGIN_NAME = "astrbot_plugin_bili_audio"
USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
)
BILI_REFERER = "https://www.bilibili.com/"
DEFAULT_TIMEOUT = 60
MAX_ERROR_CHARS = 160
# 同一次指令里 probe 与下载共用视频信息，避免重复打接口。
INFO_CACHE_TTL = 300.0
# 官方接口下的是 muxed mp4，比纯音频流大，给它一个比解析更宽松的下限。
MIN_DOWNLOAD_SECONDS = 120.0

_BV_RE = re.compile(r"(?<![0-9A-Za-z])BV[0-9A-Za-z]{10}(?![0-9A-Za-z])")
_URL_LIKE_RE = re.compile(r"(?i)(https?://|www\.|b23\.tv|bilibili\.com)")
_PAGE_ARGUMENT_RE = re.compile(r"(?i)(?<!\S)P\s*([0-9]+)(?!\S)")
_TIME_ARGUMENT_RE = re.compile(r"(?<!\S)([始末])\s*([^\s始末]*)")
_ANSI_RE = re.compile(r"\x1b\[[0-9;]*m")
_CONTROL_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f]")
_URL_CRED_RE = re.compile(r"(?i)((?:https?|socks5h?)://)[^/\s@]+@")


# --------------------------------------------------------------------------- #
# 异常与数据结构
# --------------------------------------------------------------------------- #
class UserVisibleError(Exception):
    """消息会直接回给用户；不要把堆栈或原始响应带出去。"""


class UsageError(UserVisibleError):
    pass


class MissingDependencyError(UserVisibleError):
    pass


class FfmpegMissingError(UserVisibleError):
    pass


class DownloadFailedError(UserVisibleError):
    pass


class MediaTooLargeError(UserVisibleError):
    pass


class AudioConversionError(UserVisibleError):
    pass


@dataclass(frozen=True)
class BiliTarget:
    video_id: str
    url: str


@dataclass(frozen=True)
class AudioTimeRange:
    start: int = 0
    end: int | None = None


@dataclass(frozen=True)
class MediaRequest:
    target: BiliTarget
    page_number: int | None = None
    time_range: AudioTimeRange | None = None


@dataclass
class MediaMeta:
    title: str
    duration: float
    uploader: str = ""
    webpage_url: str = ""
    page_title: str = ""
    page_number: int = 1
    info: dict[str, Any] = field(default_factory=dict, repr=False)


@dataclass
class AudioChunks:
    paths: list[Path]
    duration: float
    total_chunks: int
    truncated: bool


# --------------------------------------------------------------------------- #
# 文本、URL 与脱敏
# --------------------------------------------------------------------------- #
def redact(text: object) -> str:
    """把 URL 认证信息替换掉，避免日志泄露。"""
    return _URL_CRED_RE.sub(lambda m: f"{m.group(1)}***@", str(text))


def _strip_ansi(text: str) -> str:
    return _ANSI_RE.sub("", text or "")


def _short_error(text: object) -> str:
    cleaned = _strip_ansi(redact(text)).strip()
    cleaned = re.sub(r"(?i)^error:\s*", "", cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned)
    return cleaned[:MAX_ERROR_CHARS]


def _clean_title(title: object) -> str:
    text = _CONTROL_RE.sub("", str(title or ""))
    text = re.sub(r"\s+", " ", text).strip()
    return text[:60] or "B站视频"


_INVALID_FILENAME_RE = re.compile(r'[\\/:*?"<>|\x00-\x1f]')
_WINDOWS_RESERVED_NAMES = frozenset(
    ["CON", "PRN", "AUX", "NUL"]
    + [f"COM{i}" for i in range(1, 10)]
    + [f"LPT{i}" for i in range(1, 10)]
)


def _audio_filename(title: object, suffix: str = ".m4a") -> str:
    """用视频标题生成安全的音频文件名（去掉路径分隔符等非法字符）。"""
    name = _INVALID_FILENAME_RE.sub(" ", _clean_title(title))
    name = re.sub(r"\s+", " ", name).strip(" .")
    if not name:
        name = "B站视频"
    if name.split(".", 1)[0].upper() in _WINDOWS_RESERVED_NAMES:
        name = f"_{name}"
    return f"{name}{suffix}"


def _fmt_duration(seconds: float) -> str:
    try:
        total = max(0, int(round(float(seconds))))
    except (TypeError, ValueError):
        total = 0
    hours, rem = divmod(total, 3600)
    minutes, secs = divmod(rem, 60)
    if hours:
        return f"{hours}:{minutes:02d}:{secs:02d}"
    return f"{minutes:02d}:{secs:02d}"


def _extract_bv(text: str) -> str:
    """从用户输入里提取 BV 号（区分大小写，不接受链接）。"""
    raw = str(text or "").strip()
    if _URL_LIKE_RE.search(raw):
        return ""
    match = _BV_RE.search(raw)
    return match.group(0) if match else ""


_MEDIA_USAGE = "用法：/提取音频 BV号 [P编号] [始时间 末时间]"


def _parse_audio_timestamp(value: str, label: str) -> int:
    value = value.replace("：", ":")
    if not re.fullmatch(r"[0-9]{1,8}(?::[0-9]{1,2}){0,2}", value):
        raise UsageError(
            f"{label}时间格式不正确，请使用非负整数秒、分:秒或时:分:秒，"
            f"例如 {label}00:30。"
        )
    parts = [int(part) for part in value.split(":")]
    if any(part >= 60 for part in parts[1:]):
        raise UsageError(f"{label}时间的秒位（以及时:分:秒中的分位）须小于 60。")
    seconds = 0
    for part in parts:
        seconds = seconds * 60 + part
    return seconds


def _parse_time_matches(matches: list[re.Match]) -> AudioTimeRange | None:
    if not matches:
        return None
    values: dict[str, int] = {}
    for match in matches:
        label, value = match.groups()
        if label in values:
            raise UsageError(f"“{label}”时间只能指定一次。")
        values[label] = _parse_audio_timestamp(value, label)

    start = values.get("始", 0)
    end = values.get("末")
    if end is not None and end <= start:
        raise UsageError("末时间必须大于始时间；未指定始时间时从 00:00 开始。")
    return AudioTimeRange(start=start, end=end)


def parse_audio_time_range(text: str) -> AudioTimeRange | None:
    """读取始/末参数；时间范围功能始终可用。"""
    return _parse_time_matches(list(_TIME_ARGUMENT_RE.finditer(str(text or ""))))


def _remove_argument_matches(text: str, matches: list[re.Match]) -> str:
    spans = sorted((match.start(), match.end()) for match in matches)
    pieces: list[str] = []
    cursor = 0
    for start, end in spans:
        if start < cursor:
            continue
        pieces.append(text[cursor:start])
        cursor = end
    pieces.append(text[cursor:])
    return "".join(pieces).strip()


def parse_media_request(text: str) -> MediaRequest:
    """解析 BV、可选 P 编号和可选始末时间。"""
    raw = str(text or "").strip()
    raw = re.sub(r"^\s*[!！/／]?\s*提取音频\s*", "", raw, count=1).strip()
    if not raw or _URL_LIKE_RE.search(raw):
        raise UsageError(_MEDIA_USAGE)

    bv_matches = list(_BV_RE.finditer(raw))
    if len(bv_matches) != 1:
        raise UsageError(_MEDIA_USAGE)

    page_matches = list(_PAGE_ARGUMENT_RE.finditer(raw))
    if len(page_matches) > 1:
        raise UsageError("P编号只能指定一次。")
    page_number: int | None = None
    if page_matches:
        try:
            page_number = int(page_matches[0].group(1))
        except (TypeError, ValueError):
            page_number = 0
        if page_number < 1:
            raise UsageError("P编号须为正整数。")

    time_matches = list(_TIME_ARGUMENT_RE.finditer(raw))
    time_range = _parse_time_matches(time_matches)
    consumed = bv_matches + page_matches + time_matches
    remainder = _remove_argument_matches(raw, consumed)
    if remainder:
        raise UsageError(_MEDIA_USAGE)

    video_id = bv_matches[0].group(0)
    return MediaRequest(
        target=BiliTarget(
            video_id=video_id,
            url=f"https://www.bilibili.com/video/{video_id}",
        ),
        page_number=page_number,
        time_range=time_range,
    )


async def parse_bili_target(text: str) -> BiliTarget:
    """把 BV 号解析成规范的 B 站视频地址。"""
    return parse_media_request(text).target


# --------------------------------------------------------------------------- #
# 配置
# --------------------------------------------------------------------------- #
def _as_bool(value: object, default: bool) -> bool:
    if isinstance(value, bool):
        return value
    if isinstance(value, str):
        lowered = value.strip().lower()
        if lowered in {"1", "true", "yes", "on", "y"}:
            return True
        if lowered in {"0", "false", "no", "off", "n"}:
            return False
    if isinstance(value, (int, float)):
        return bool(value)
    return default


def _as_int(value: object, default: int, low: int, high: int) -> int:
    try:
        number = int(float(value))  # 配置页偶尔会给出 "60.0"
    except (TypeError, ValueError, OverflowError):
        return default
    return max(low, min(number, high))


def _as_float(value: object, default: float, low: float, high: float) -> float:
    try:
        number = float(value)
    except (TypeError, ValueError, OverflowError):
        return default
    if math.isnan(number) or math.isinf(number):
        return default
    return max(low, min(number, high))


@dataclass
class PluginSettings:
    max_audio_mb: int = 100
    audio_chunk_seconds: int = 60
    max_audio_chunks: int = 30
    audio_send_interval: float = 0.6
    send_progress: bool = True
    cooldown_seconds: int = 20
    max_concurrent: int = 1
    timeout_seconds: int = DEFAULT_TIMEOUT
    enable_slicing: bool = False
    proxy: str = ""
    cleanup_delay_seconds: float = 600.0

    @property
    def max_audio_bytes(self) -> int:
        return self.max_audio_mb * 1024 * 1024

    @classmethod
    def from_config(cls, raw: dict | None) -> PluginSettings:
        raw = raw or {}

        def get(key: str, default: object = None) -> object:
            value = raw.get(key, default)
            return default if value is None else value

        return cls(
            max_audio_mb=_as_int(get("max_audio_mb", 100), 100, 1, 100),
            audio_chunk_seconds=_as_int(
                get("audio_chunk_seconds", 60), 60, 1, 60
            ),
            max_audio_chunks=_as_int(get("max_audio_chunks", 30), 30, 1, 120),
            audio_send_interval=_as_float(
                get("audio_send_interval", 0.6), 0.6, 0.0, 5.0
            ),
            send_progress=_as_bool(get("send_progress", True), True),
            cooldown_seconds=_as_int(get("cooldown_seconds", 20), 20, 0, 600),
            max_concurrent=_as_int(get("max_concurrent", 1), 1, 1, 3),
            timeout_seconds=_as_int(
                get("timeout_seconds", DEFAULT_TIMEOUT), DEFAULT_TIMEOUT, 10, 600
            ),
            enable_slicing=_as_bool(get("enable_slicing", False), False),
            proxy=str(get("proxy", "") or "").strip(),
        )


# --------------------------------------------------------------------------- #
# ffmpeg 与 WAV
# --------------------------------------------------------------------------- #
def _imageio_ffmpeg_exe() -> str | None:
    try:
        import imageio_ffmpeg
    except ImportError:
        return None
    try:
        exe = imageio_ffmpeg.get_ffmpeg_exe()
    except Exception as exc:  # 下载/解压失败等
        logger.debug("imageio-ffmpeg unavailable: %s", redact(exc))
        return None
    if exe and Path(exe).is_file():
        return str(Path(exe).resolve())
    return None


def resolve_ffmpeg() -> str:
    """按 PATH -> imageio-ffmpeg 的顺序找到 ffmpeg。"""
    found = shutil.which("ffmpeg")
    if found:
        return str(Path(found).resolve())

    bundled = _imageio_ffmpeg_exe()
    if bundled:
        return bundled

    raise FfmpegMissingError(
        "未找到 ffmpeg，无法提取音频。请安装 ffmpeg，或重新安装插件依赖"
        "（imageio-ffmpeg 会自带二进制）。"
    )


async def _run_ffmpeg(
    command: list[str],
    target: Path,
    timeout: float,
    processes: set[asyncio.subprocess.Process] | None,
) -> None:
    """执行 ffmpeg；超时或取消时终止子进程，失败时抛 AudioConversionError。"""
    creationflags = (
        getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0
    )
    popen_kwargs: dict[str, Any] = {}
    if os.name == "nt":
        popen_kwargs["creationflags"] = creationflags

    # 不用 PIPE 读 stderr：某些沙箱/Windows 环境会拒绝创建匿名管道；
    # 写日志文件同样能拿到错误详情，且对长输出更稳。
    log_path = target.parent / "ffmpeg.log"
    with open(log_path, "wb") as log_file:
        process = await asyncio.create_subprocess_exec(
            *command,
            stdout=subprocess.DEVNULL,
            stderr=log_file,
            **popen_kwargs,
        )
        if processes is not None:
            processes.add(process)
        try:
            try:
                await asyncio.wait_for(process.wait(), timeout=timeout)
            except asyncio.TimeoutError as exc:
                await _kill_process(process)
                raise AudioConversionError("音频转码超时，请换更短的视频。") from exc
            except asyncio.CancelledError:
                await _kill_process(process)
                raise
            except Exception:
                await _kill_process(process)
                raise
        finally:
            if processes is not None:
                processes.discard(process)

    if process.returncode != 0:
        logger.warning("ffmpeg 转码失败：%s", _short_error(_read_text_tail(log_path)))
        raise AudioConversionError("音频转码失败，请确认所选视频包含有效音轨。")


_Result = TypeVar("_Result")


async def _run_wav_io(func: Callable[..., _Result], *args: Any) -> _Result:
    # 协程被取消时，线程仍会写文件。等待它关闭文件再清理工作目录。
    task = asyncio.create_task(asyncio.to_thread(func, *args))
    try:
        return await asyncio.shield(task)
    except asyncio.CancelledError:
        await asyncio.gather(task, return_exceptions=True)
        raise


async def convert_to_wav(
    source: Path,
    target: Path,
    ffmpeg: str,
    timeout: float = 60.0,
    processes: set[asyncio.subprocess.Process] | None = None,
    time_range: AudioTimeRange | None = None,
) -> Path:
    """把任意音频转成 16kHz 单声道 16-bit PCM WAV，方便切片与 silk 编码。"""
    target.parent.mkdir(parents=True, exist_ok=True)

    if source.suffix.lower() == ".wav":
        try:
            with wave.open(str(source), "rb") as wav:
                if (
                    wav.getnchannels() == 1
                    and wav.getsampwidth() == 2
                    and wav.getframerate() == 16000
                ):
                    if time_range is None:
                        await _run_wav_io(shutil.copyfile, source, target)
                    else:
                        await _run_wav_io(trim_wav, source, target, time_range)
                    return target
        except (wave.Error, EOFError, OSError):
            pass

    # 先重采样再按 PCM 帧截取，保持与整段 WAV 裁剪相同的边界。
    filters = []
    if time_range is not None:
        trim = f"atrim=start_sample={time_range.start * 16000}"
        if time_range.end is not None:
            trim += f":end_sample={time_range.end * 16000}"
        filters = ["-af", f"aresample=16000,{trim},asetpts=PTS-STARTPTS"]

    command = [
        ffmpeg,
        "-hide_banner",
        "-loglevel",
        "error",
        "-nostdin",
        "-y",
        "-protocol_whitelist",
        "file",
        "-i",
        str(source),
        "-vn",
        *filters,
        "-ac",
        "1",
        "-ar",
        "16000",
        "-c:a",
        "pcm_s16le",
        str(target),
    ]
    await _run_ffmpeg(command, target, timeout, processes)

    if _wav_duration(target) <= 0:
        if time_range is not None and time_range.start:
            raise UsageError("始时间必须小于音频总时长。")
        raise AudioConversionError("音频为空，无法发送。")
    return target


def _wav_duration(path: Path) -> float:
    try:
        with wave.open(str(path), "rb") as wav:
            return wav.getnframes() / wav.getframerate()
    except (OSError, EOFError, wave.Error, ZeroDivisionError) as exc:
        raise AudioConversionError("音频转码失败：没有生成有效的 WAV 文件。") from exc


async def encode_audio_file(
    wav_path: Path,
    target: Path,
    ffmpeg: str,
    timeout: float = 120.0,
    processes: set[asyncio.subprocess.Process] | None = None,
) -> Path:
    """把 WAV 压成体积较小的 m4a（AAC），用作语音发送失败时的音频文件。"""
    target.parent.mkdir(parents=True, exist_ok=True)
    command = [
        ffmpeg,
        "-hide_banner",
        "-loglevel",
        "error",
        "-nostdin",
        "-y",
        "-i",
        str(wav_path),
        "-vn",
        "-ac",
        "1",
        "-ar",
        "24000",
        "-c:a",
        "aac",
        "-b:a",
        "64k",
        str(target),
    ]
    await _run_ffmpeg(command, target, timeout, processes)

    if not target.exists() or target.stat().st_size <= 0:
        raise AudioConversionError("音频转码失败：没有生成有效的音频文件。")
    return target


def trim_wav(
    wav_path: Path,
    target: Path,
    time_range: AudioTimeRange,
) -> tuple[float, float]:
    """按实际 PCM 帧提取范围，返回实际始末秒数；分块读写以限制内存占用。"""
    with wave.open(str(wav_path), "rb") as source:
        frame_rate = source.getframerate()
        total_frames = source.getnframes()
        if frame_rate <= 0 or total_frames <= 0:
            raise AudioConversionError("音频为空，无法提取指定范围。")

        start_frame = time_range.start * frame_rate
        end_frame = total_frames
        if time_range.end is not None:
            end_frame = min(end_frame, time_range.end * frame_rate)
        if start_frame >= total_frames:
            raise UsageError(
                "始时间必须小于音频总时长"
                f"（{_fmt_duration(total_frames / frame_rate)}）。"
            )
        if start_frame < 0 or end_frame <= start_frame:
            raise UsageError("时间范围无效，始时间须非负，末时间须大于始时间。")

        target.parent.mkdir(parents=True, exist_ok=True)
        source.setpos(start_frame)
        frame_size = source.getnchannels() * source.getsampwidth()
        if frame_size <= 0:
            raise AudioConversionError("音频格式异常，无法提取指定范围。")
        remaining = end_frame - start_frame
        with wave.open(str(target), "wb") as output:
            output.setnchannels(source.getnchannels())
            output.setsampwidth(source.getsampwidth())
            output.setframerate(frame_rate)
            while remaining > 0:
                frames = source.readframes(min(65536, remaining))
                count = len(frames) // frame_size
                if count <= 0:
                    raise AudioConversionError("音频裁剪失败：音频数据不完整。")
                output.writeframesraw(frames)
                remaining -= count

    return start_frame / frame_rate, end_frame / frame_rate


def slice_wav(
    wav_path: Path,
    chunk_seconds: int,
    max_chunks: int,
    outdir: Path,
) -> AudioChunks:
    """按固定时长把 WAV 切片；不重编码，只重写 PCM 帧。"""
    chunk_seconds = max(1, int(chunk_seconds))
    max_chunks = max(1, int(max_chunks))
    outdir.mkdir(parents=True, exist_ok=True)

    with wave.open(str(wav_path), "rb") as source:
        channels = source.getnchannels()
        sample_width = source.getsampwidth()
        frame_rate = source.getframerate()
        total_frames = source.getnframes()
        if frame_rate <= 0 or total_frames <= 0:
            raise AudioConversionError("音频为空，无法切片。")

        frames_per_chunk = max(1, int(frame_rate * chunk_seconds))
        total_chunks = max(1, math.ceil(total_frames / frames_per_chunk))
        limit = min(total_chunks, max_chunks)
        paths: list[Path] = []

        for index in range(limit):
            remaining = total_frames - index * frames_per_chunk
            count = min(frames_per_chunk, remaining)
            frames = source.readframes(count)
            if len(frames) != count * channels * sample_width:
                raise AudioConversionError("音频切片失败：音频数据不完整。")
            chunk_path = outdir / f"part_{index + 1:03d}.wav"
            with wave.open(str(chunk_path), "wb") as target:
                target.setnchannels(channels)
                target.setsampwidth(sample_width)
                target.setframerate(frame_rate)
                target.writeframes(frames)
            paths.append(chunk_path)

        duration = total_frames / frame_rate
        return AudioChunks(
            paths=paths,
            duration=duration,
            total_chunks=total_chunks,
            truncated=total_chunks > limit,
        )


# --------------------------------------------------------------------------- #
# 错误码翻译
# --------------------------------------------------------------------------- #
def map_api_error(exc: BaseException) -> UserVisibleError:
    """把官方接口异常翻译成可以直接回给用户的提示。"""
    if isinstance(exc, UserVisibleError):
        return exc

    if _bili_api is not None and isinstance(exc, _bili_api.BiliDownloadError):
        if exc.too_large:
            return MediaTooLargeError("视频源文件超过 max_audio_mb 上限，已停止下载。")
        if isinstance(exc, _bili_api.BiliDownloadTimeout):
            return DownloadFailedError("下载超时，请稍后重试。")
        return DownloadFailedError("视频源文件下载失败，请稍后重试。")

    if _bili_api is not None and isinstance(exc, _bili_api.BiliApiError):
        code = exc.numeric_code
        if exc.region_limited:
            return DownloadFailedError(
                "该视频在当前地区不可用（地区限制），请配置国内出口的代理后重试。"
            )
        if exc.transport_error:
            return DownloadFailedError(f"B 站{exc.stage}时连接失败，请检查服务器网络或代理配置。")
        if exc.retryable:
            return DownloadFailedError("B 站拒绝了请求，请稍后重试。")
        if exc.http_status is not None:
            return DownloadFailedError(f"B 站{exc.stage}失败（HTTP {exc.http_status}）。")
        if code is None:
            return DownloadFailedError(f"B 站{exc.stage}失败，详情请查看插件日志。")
        if exc.fatal:
            return DownloadFailedError("视频不存在、已删除或当前不可见。")
        return DownloadFailedError(f"B 站接口返回错误（code={code}），请稍后重试。")

    return DownloadFailedError("下载失败，请检查网络和代理配置。")


def _view_page(
    data: dict[str, Any], page_number: int | None = None
) -> tuple[int, dict[str, Any] | None]:
    """选择 view 数据中的分P；未指定时选择 P1。"""
    raw_pages = data.get("pages")
    pages = [item for item in raw_pages or [] if isinstance(item, dict)]
    requested = page_number or 1
    if not pages:
        if requested != 1:
            raise UsageError(f"该视频没有 P{requested}，无法提取该选集。")
        return 1, None

    for index, page in enumerate(pages, start=1):
        try:
            listed_number = int(page.get("page") or index)
        except (TypeError, ValueError):
            listed_number = index
        if listed_number == requested:
            return listed_number, page

    raise UsageError(f"该视频没有 P{requested}，可选范围为 P1-P{len(pages)}。")


def _page_cid(data: dict[str, Any], page_number: int | None = None) -> int | None:
    selected_number, page = _view_page(data, page_number)
    if page is not None:
        try:
            cid = int(page.get("cid") or 0)
        except (TypeError, ValueError):
            cid = 0
        if cid > 0:
            return cid
        if selected_number != 1:
            return None

    try:
        cid = int(data.get("cid") or 0)
    except (TypeError, ValueError):
        cid = 0
    return cid or None


def _page_duration(data: dict[str, Any], page: dict[str, Any] | None) -> float:
    if page is not None:
        duration = _as_float(page.get("duration"), 0.0, 0.0, 86400.0)
        if duration > 0:
            return duration
    return _as_float(data.get("duration"), 0.0, 0.0, 86400.0)


def _page_title(page: dict[str, Any] | None, number: int) -> str:
    if page is not None:
        title = _clean_title(page.get("part") or page.get("title"))
        if title != "B站视频":
            return title
    return f"P{number}"


def _view_cid(data: dict[str, Any], page_number: int | None = None) -> int | None:
    """从 view 接口结果里取所选分P 的 cid。"""
    return _page_cid(data, page_number)


def _read_text_tail(path: Path, limit: int = 8192) -> str:
    try:
        with open(path, "rb") as handle:
            handle.seek(0, os.SEEK_END)
            size = handle.tell()
            handle.seek(max(0, size - limit))
            return handle.read().decode("utf-8", "replace")
    except OSError:
        return ""


async def _kill_process(process: asyncio.subprocess.Process) -> None:
    """确保超时/取消时子进程被终止，避免留下孤儿进程。"""
    if process.returncode is not None:
        return
    try:
        process.kill()
    except (ProcessLookupError, OSError):
        pass
    try:
        await asyncio.wait_for(process.wait(), timeout=5)
    except (asyncio.TimeoutError, ProcessLookupError, OSError):
        pass


class BiliService:
    """通过 B 站官方接口获取视频信息与音频源文件。"""

    def __init__(self, settings: PluginSettings, ffmpeg: str | None = None):
        self.settings = settings
        self.ffmpeg = ffmpeg
        self.active_processes: set[asyncio.subprocess.Process] = set()
        # 匿名设备指纹和视频信息缓存，减少接口风控与重复请求。
        self._buvid: dict[str, str] = {}
        self._view_cache: dict[str, tuple[float, dict[str, Any]]] = {}

    def set_ffmpeg(self, ffmpeg: str) -> None:
        self.ffmpeg = ffmpeg

    async def aclose(self) -> None:
        """插件卸载时终止仍在运行的 ffmpeg 子进程。"""
        for process in list(self.active_processes):
            await _kill_process(process)
        self.active_processes.clear()

    def _base_headers(self) -> dict[str, str]:
        return {
            "User-Agent": USER_AGENT,
            "Referer": BILI_REFERER,
            "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
        }

    def _api_headers(self) -> dict[str, str]:
        headers = self._base_headers()
        if self._buvid:
            headers["Cookie"] = "; ".join(
                f"{name}={value}" for name, value in self._buvid.items()
            )
        return headers

    @property
    def direct_enabled(self) -> bool:
        """官方接口是否可用（缺少 httpx 或 bili_api 时不可用）。"""
        return DIRECT_API_AVAILABLE

    def _client(self, *, media: bool = False) -> Any:
        timeout = float(self.settings.timeout_seconds)
        return _bili_api.build_client(
            proxy=self.settings.proxy,
            media=media,
            timeout=httpx.Timeout(
                connect=min(10.0, timeout),
                read=min(30.0, max(10.0, timeout / 2)),
                write=min(30.0, max(10.0, timeout / 2)),
                pool=5.0,
            ),
        )

    async def _ensure_buvid(self, client: Any, *, refresh: bool = False) -> None:
        """缓存匿名设备指纹；refresh 时重新申请一个。"""
        if self._buvid and not refresh:
            return
        try:
            values = await _bili_api.fetch_buvid(
                client, headers=self._base_headers()
            )
        except Exception as exc:
            logger.debug("B 站设备指纹获取失败，继续匿名请求：%s", redact(exc))
            return
        if values:
            self._buvid = values

    async def _request_api(
        self, fetch: Callable[..., Awaitable[_Result]], *args: Any
    ) -> _Result:
        """短暂故障只重试一次，连接故障时复用已有的匿名设备信息。"""
        async def request_once(*, refresh: bool = False) -> _Result:
            async with self._client() as client:
                await self._ensure_buvid(client, refresh=refresh)
                return await fetch(client, *args, headers=self._api_headers())

        try:
            return await request_once()
        except _bili_api.BiliApiError as exc:
            if not exc.retryable:
                raise
            refresh = not exc.transport_error and exc.http_status is None
            logger.info("B站%s，稍后重试一次。", exc)
        await asyncio.sleep(1.5)
        return await request_once(refresh=refresh)

    async def _direct_view(self, bvid: str) -> dict[str, Any]:
        now = time.monotonic()
        cached = self._view_cache.get(bvid)
        if cached and now < cached[0]:
            return cached[1]
        data = await self._request_api(_bili_api.fetch_video, bvid)
        self._view_cache[bvid] = (time.monotonic() + INFO_CACHE_TTL, data)
        while len(self._view_cache) > 32:
            self._view_cache.pop(next(iter(self._view_cache)))
        return data

    async def _direct_play_info(self, bvid: str, cid: int) -> _bili_api.PlayInfo:
        return await self._request_api(_bili_api.fetch_play_info, bvid, cid)

    async def _direct_download(
        self, play: _bili_api.PlayInfo, workdir: Path, deadline: float
    ) -> Path:
        remaining = self.settings.max_audio_bytes
        # 部分分段大小未知时，也先检查已知部分的总和。
        if sum(part.size or 0 for part in play.segments) > remaining:
            raise _bili_api.BiliDownloadError("源文件超过大小上限", too_large=True)

        files: list[Path] = []
        async with self._client(media=True) as client:
            for index, part in enumerate(play.segments, 1):
                dest = workdir / f"source_{index}.mp4"
                written = await _bili_api.download_media(
                    client,
                    part.urls,
                    dest,
                    headers=self._base_headers(),
                    max_bytes=remaining,
                    deadline=deadline,
                    expected_size=part.size,
                )
                remaining -= written
                files.append(dest)

        if len(files) == 1:
            return files[0]

        # concat 只引用本地生成的相对文件名，按分段顺序解码独立的 MP4。
        manifest = workdir / "source.ffconcat"
        manifest.write_text(
            "ffconcat version 1.0\n" + "".join(f"file {file.name}\n" for file in files),
            encoding="ascii",
            newline="\n",
        )
        return manifest

    async def _direct_audio(
        self,
        target: BiliTarget,
        workdir: Path,
        page_number: int | None = None,
    ) -> Path:
        data = await self._direct_view(target.video_id)
        cid = _view_cid(data, page_number)
        if not cid:
            raise DownloadFailedError("B 站接口没有返回所选视频分P信息。")

        play = await self._direct_play_info(target.video_id, cid)
        budget = max(self.settings.timeout_seconds, MIN_DOWNLOAD_SECONDS)
        deadline = time.monotonic() + budget
        try:
            return await self._direct_download(play, workdir, deadline)
        except _bili_api.BiliDownloadError as exc:
            if exc.too_large or isinstance(exc, _bili_api.BiliDownloadTimeout):
                raise
            if time.monotonic() >= deadline:
                raise DownloadFailedError("下载超时，请稍后重试。") from exc
            logger.info("B 站 CDN 下载失败（%s），重新获取播放地址后重试。", exc)

        try:
            play = await asyncio.wait_for(
                self._direct_play_info(target.video_id, cid),
                timeout=deadline - time.monotonic(),
            )
        except asyncio.TimeoutError as exc:
            raise DownloadFailedError("下载超时，请稍后重试。") from exc
        return await self._direct_download(play, workdir, deadline)

    @staticmethod
    def _direct_meta(
        data: dict[str, Any],
        target: BiliTarget,
        page_number: int | None = None,
    ) -> MediaMeta:
        selected_number, page = _view_page(data, page_number)
        owner = data.get("owner")
        uploader = str(owner.get("name") or "") if isinstance(owner, dict) else ""
        return MediaMeta(
            title=_clean_title(data.get("title")),
            duration=_page_duration(data, page),
            uploader=uploader,
            webpage_url=target.url,
            page_title=_page_title(page, selected_number),
            page_number=selected_number,
            info={"source": "bilibili-api", "page_number": selected_number},
        )

    async def probe(
        self, target: BiliTarget, page_number: int | None = None
    ) -> MediaMeta:
        if not self.direct_enabled:
            raise MissingDependencyError(
                "缺少 httpx 或 bili_api.py，无法访问 B 站官方接口。"
            )
        try:
            data = await self._direct_view(target.video_id)
        except Exception as exc:
            raise map_api_error(exc) from exc
        return self._direct_meta(data, target, page_number)

    async def fetch_audio(
        self,
        target: BiliTarget,
        workdir: Path,
        page_number: int | None = None,
    ) -> Path:
        if not self.direct_enabled:
            raise MissingDependencyError(
                "缺少 httpx 或 bili_api.py，无法访问 B 站官方接口。"
            )
        attempt = workdir / "api"
        attempt.mkdir(parents=True, exist_ok=True)
        try:
            return await self._direct_audio(target, attempt, page_number)
        except Exception as exc:
            shutil.rmtree(attempt, ignore_errors=True)
            raise map_api_error(exc) from exc


# --------------------------------------------------------------------------- #
# 消息组件兼容层
# --------------------------------------------------------------------------- #
def _make_record_component(path: Path) -> Record:
    factory = getattr(Record, "fromFileSystem", None)
    if callable(factory):
        return factory(str(path))
    return Record(file=str(path), path=str(path))


def _make_file_component(path: Path, name: str) -> File:
    return File(file=str(path), name=name)


# --------------------------------------------------------------------------- #
# 插件主体
# --------------------------------------------------------------------------- #
def _build_supported_platforms():
    enum = filter.PlatformAdapterType
    supported = enum.AIOCQHTTP | enum.QQOFFICIAL
    extra = getattr(enum, "QQOFFICIAL_WEBHOOK", None)
    if extra is not None:
        supported |= extra
    return supported


_SUPPORTED_PLATFORMS = _build_supported_platforms()


class BiliMediaPlugin(Star):
    def __init__(self, context: Context, config: dict | None = None):
        super().__init__(context)
        self.settings = PluginSettings.from_config(config or {})
        self.service = BiliService(self.settings)
        self._semaphore = asyncio.Semaphore(self.settings.max_concurrent)
        self._cooldowns: dict[str, float] = {}
        self._ffmpeg: str | None = None
        self._tmp_dirs: set[Path] = set()
        self._cleanup_tasks: set[asyncio.Task] = set()
        self._cleanup_delay = self.settings.cleanup_delay_seconds

    # ---------------------------- 指令入口 ---------------------------- #
    @filter.command("提取音频")
    @filter.platform_adapter_type(_SUPPORTED_PLATFORMS)
    async def extract_audio(self, event: AstrMessageEvent, bvid: str = ""):
        async with aclosing(self._handle_media(event, bvid)) as results:
            async for result in results:
                yield result

    # ---------------------------- 主流程 ------------------------------ #
    async def _handle_media(self, event: AstrMessageEvent, bvid: str):
        self._block_llm(event)

        # AstrBot 的 bvid 参数通常只含第一个空白分隔词；完整参数从消息文本读取。
        query = self._strip_command(event) or str(bvid or "").strip()

        try:
            request = parse_media_request(query)
            target = request.target
            page_number = request.page_number
            time_range = request.time_range
        except UserVisibleError as exc:
            yield event.plain_result(str(exc))
            return

        remaining = self._cooldown_remaining(event)
        if remaining > 0:
            yield event.plain_result(
                f"操作太频繁，请 {math.ceil(remaining)} 秒后再试。"
            )
            return

        workdir: Path | None = None
        acquired = False
        success = False
        try:
            try:
                await asyncio.wait_for(self._semaphore.acquire(), timeout=15.0)
                acquired = True
            except asyncio.TimeoutError:
                yield event.plain_result("当前任务较多，请稍后再试。")
                return

            # 同一用户可能有多条请求同时排队，实际取得名额后再计冷却。
            remaining = self._cooldown_remaining(event)
            if remaining > 0:
                yield event.plain_result(f"操作太频繁，请 {math.ceil(remaining)} 秒后再试。")
                return
            self._mark_cooldown(event)

            workdir = Path(tempfile.mkdtemp(prefix="astrbot_bili_audio_"))
            self._tmp_dirs.add(workdir)
            ffmpeg = await self._ensure_ffmpeg()

            meta = await self.service.probe(target, page_number)
            if time_range is not None and 0 < meta.duration < time_range.start:
                raise UsageError(
                    f"始时间必须小于音频总时长（{_fmt_duration(meta.duration)}）。"
                )
            source = await self.service.fetch_audio(target, workdir, page_number)
            wav_path = workdir / "audio.wav"
            await convert_to_wav(
                source,
                wav_path,
                ffmpeg,
                timeout=min(60.0, float(self.settings.timeout_seconds)),
                processes=self.service.active_processes,
                time_range=time_range,
            )
            shutil.rmtree(workdir / "api", ignore_errors=True)

            if self.settings.send_progress:
                selected_range = None
                if time_range is not None:
                    selected_range = AudioTimeRange(
                        start=time_range.start,
                        end=time_range.start + max(1, round(_wav_duration(wav_path))),
                    )
                yield event.plain_result(
                    self._progress_text(
                        meta,
                        selected_range,
                        page_selected=page_number is not None,
                    )
                )

            paths = [wav_path]
            chunks = None
            if self.settings.enable_slicing:
                chunks = await _run_wav_io(
                    slice_wav,
                    wav_path,
                    self.settings.audio_chunk_seconds,
                    self.settings.max_audio_chunks,
                    workdir / "chunks",
                )
                paths = chunks.paths

            for index, path in enumerate(paths):
                self._track_file(event, path)
                mode = await self._send_audio(event, path, wav_path, meta.title, ffmpeg)
                if mode == "failed":
                    yield event.plain_result("语音与音频文件都发送失败，请稍后重试。")
                    return
                success = True
                if mode == "file":
                    # 回退文件包含完整选区，只发送一次。
                    return
                if index + 1 < len(paths):
                    await asyncio.sleep(self.settings.audio_send_interval)

            if chunks and chunks.truncated:
                yield event.plain_result(
                    f"音频共 {_fmt_duration(chunks.duration)}，超过单次 "
                    f"{len(paths)} 段限制，仅发送前 {len(paths)} 段"
                    f"（每段 {self.settings.audio_chunk_seconds} 秒）。"
                )

        except UserVisibleError as exc:
            cause = exc.__cause__
            if _bili_api and isinstance(
                cause, (_bili_api.BiliApiError, _bili_api.BiliDownloadError)
            ):
                route = "代理" if self.settings.proxy else "直连"
                logger.warning("B站音频处理失败（%s）：%s", route, cause)
            else:
                logger.warning("B站音频处理失败：%s", redact(str(exc)))
            yield event.plain_result(str(exc))
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.error("B站音频处理出现未预期错误", exc_info=True)
            yield event.plain_result("处理失败，请稍后再试。详情已写入日志。")
        finally:
            if acquired:
                self._semaphore.release()
            if workdir is not None:
                if success:
                    self._schedule_cleanup(workdir)
                else:
                    self._rmtree(workdir)

    # ---------------------------- 辅助 -------------------------------- #
    async def _ensure_ffmpeg(self) -> str:
        if self._ffmpeg is None:
            # imageio-ffmpeg 首次解析/解压二进制可能阻塞，不能放在事件循环里。
            self._ffmpeg = await asyncio.to_thread(resolve_ffmpeg)
            self.service.set_ffmpeg(self._ffmpeg)
        return self._ffmpeg

    def _block_llm(self, event: AstrMessageEvent) -> None:
        setter = getattr(event, "should_call_llm", None)
        if callable(setter):
            try:
                setter(False)
            except Exception:
                logger.debug("should_call_llm(False) 调用失败", exc_info=True)

    def _strip_command(self, event: AstrMessageEvent) -> str:
        text = str(event.get_message_str() or "").strip()
        return re.sub(
            r"^\s*[!！/／]?\s*提取音频\s*", "", text, count=1
        ).strip()

    def _cooldown_key(self, event: AstrMessageEvent) -> str:
        platform = ""
        sender = ""
        try:
            platform = str(event.get_platform_name() or "")
            sender = str(event.get_sender_id() or "")
        except Exception:
            pass
        if not sender:
            try:
                sender = str(event.get_group_id() or "")
            except Exception:
                sender = ""
        return f"{platform}:{sender or 'unknown'}"

    def _cooldown_remaining(self, event: AstrMessageEvent) -> float:
        key = self._cooldown_key(event)
        now = time.monotonic()
        if len(self._cooldowns) > 512:
            self._cooldowns = {
                item: until for item, until in self._cooldowns.items() if until > now
            }
        until = self._cooldowns.get(key, 0.0)
        if until <= now:
            self._cooldowns.pop(key, None)
            return 0.0
        return until - now

    def _mark_cooldown(self, event: AstrMessageEvent) -> None:
        seconds = self.settings.cooldown_seconds
        if seconds > 0:
            self._cooldowns[self._cooldown_key(event)] = time.monotonic() + seconds

    def _progress_text(
        self,
        meta: MediaMeta,
        time_range: AudioTimeRange | None = None,
        *,
        page_selected: bool = False,
    ) -> str:
        lines = [f"标题：{_clean_title(meta.title)}"]
        if page_selected:
            page_title = meta.page_title or f"P{meta.page_number}"
            lines.append(f"选集：{_clean_title(page_title)}")
        lines.append(f"时长：{_fmt_duration(meta.duration)}")
        if time_range is not None:
            start = _fmt_duration(time_range.start)
            end = (
                _fmt_duration(time_range.end)
                if time_range.end is not None
                else (_fmt_duration(meta.duration) if meta.duration > 0 else "结尾")
            )
            lines.append(f"已选取：{start} 至 {end}")
        return "\n".join(lines)

    async def _send_audio(
        self,
        event: AstrMessageEvent,
        voice_path: Path,
        fallback_wav: Path,
        title: str,
        ffmpeg: str,
    ) -> str:
        """发送语音条；失败时改发以视频标题命名的音频文件。

        返回 "voice"（语音已发送）、"file"（已改发文件）或 "failed"。
        """
        try:
            await event.send(MessageChain([_make_record_component(voice_path)]))
            return "voice"
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            logger.warning("语音条发送失败，改发音频文件：%s", redact(exc))

        try:
            file_path, file_name = await self._fallback_audio_file(
                fallback_wav, title, ffmpeg
            )
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.error("生成降级音频文件失败", exc_info=True)
            return "failed"

        self._track_file(event, file_path)
        try:
            await event.send(
                MessageChain(
                    [
                        Plain("语音条发送失败，已改为发送音频文件。"),
                        _make_file_component(file_path, file_name),
                    ]
                )
            )
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.error("发送降级音频文件失败", exc_info=True)
            return "failed"
        return "file"

    async def _fallback_audio_file(
        self, wav_path: Path, title: str, ffmpeg: str
    ) -> tuple[Path, str]:
        """生成降级音频文件；m4a 转码失败时退回 WAV。"""
        name = _audio_filename(title)
        try:
            path = await encode_audio_file(
                wav_path,
                wav_path.with_name(name),
                ffmpeg,
                timeout=120.0,
                processes=self.service.active_processes,
            )
            return path, name
        except (AudioConversionError, OSError) as exc:
            logger.warning("m4a 转码失败，改发 WAV：%s", redact(str(exc)))

        return wav_path, _audio_filename(title, ".wav")

    def _track_file(self, event: AstrMessageEvent, path: Path) -> None:
        tracker = getattr(event, "track_temporary_local_file", None)
        if callable(tracker):
            try:
                tracker(str(path))
            except Exception:
                logger.debug("track_temporary_local_file 调用失败", exc_info=True)

    def _schedule_cleanup(self, path: Path) -> None:
        delay = float(self._cleanup_delay)
        if delay <= 0:
            self._rmtree(path)
            return
        try:
            loop = asyncio.get_running_loop()
        except RuntimeError:
            self._rmtree(path)
            return

        async def cleanup() -> None:
            try:
                await asyncio.sleep(delay)
            finally:
                self._rmtree(path)

        task = loop.create_task(cleanup())
        self._cleanup_tasks.add(task)
        task.add_done_callback(self._cleanup_tasks.discard)

    def _rmtree(self, path: Path) -> None:
        self._tmp_dirs.discard(path)
        shutil.rmtree(path, ignore_errors=True)

    async def terminate(self) -> None:
        """插件卸载/重载时清理临时文件与后台任务。"""
        tasks = list(self._cleanup_tasks)
        for task in tasks:
            task.cancel()
        if tasks:
            await asyncio.gather(*tasks, return_exceptions=True)
        await self.service.aclose()
        for path in list(self._tmp_dirs):
            self._rmtree(path)
        logger.debug("astrbot_plugin_bili_audio 已卸载")
