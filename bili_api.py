"""B 站官方接口客户端：视频信息、播放地址与流式下载。

只从 api.bilibili.com 获取播放信息，按官方接口返回的地址下载媒体。
``httpx`` 只在运行时使用（插件环境由 AstrBot 提供）；本模块可以被没有
``httpx`` 的环境导入，方便离线测试。

使用 ``platform=html5`` 的 MP4 播放接口。``durl`` 的每一项是一段媒体，
只有同一项中的主地址和备用地址可以互相替换。
"""

from __future__ import annotations

import asyncio
import ipaddress
import os
import re
import socket
import time
from dataclasses import dataclass
from functools import partial
from pathlib import Path
from typing import Any, Mapping, Sequence
from urllib.parse import urlsplit

try:  # pragma: no cover - 缺少 httpx 时模块仍可导入
    import httpx
except ImportError:  # pragma: no cover
    httpx = None  # type: ignore[assignment]

VIEW_URL = "https://api.bilibili.com/x/web-interface/view"
PLAYURL_URL = "https://api.bilibili.com/x/player/playurl"
BUVID_URL = "https://api.bilibili.com/x/frontend/finger/spi"

# 可重试的接口业务码，和 HTTP 状态码分开处理。
RETRYABLE_CODES = frozenset({-352, -403, -412, 567})
# 视频本身不可用：重试没有意义。
FATAL_CODES = frozenset({-404, 62002, 62004, 62012})
# 地区/版权限制。
REGION_CODES = frozenset({-10403, 87008})

CHUNK_SIZE = 256 * 1024


class BiliApiError(Exception):
    """B 站接口返回了非 0 业务码，或响应无法解析。"""

    def __init__(
        self,
        code: Any,
        message: str = "",
        *,
        stage: str = "接口请求",
        http_status: int | None = None,
    ) -> None:
        self.code = code
        self.message = message
        self.stage = stage
        self.http_status = http_status
        if http_status is not None:
            detail = f"HTTP {http_status}"
        elif self.numeric_code is not None:
            detail = f"API code={self.numeric_code}"
        else:
            detail = message or "响应异常"
        super().__init__(f"{stage}失败（{detail}）")

    def _numeric(self) -> int | None:
        try:
            return int(self.code)
        except (TypeError, ValueError, OverflowError):
            return None

    @property
    def numeric_code(self) -> int | None:
        return self._numeric()

    @property
    def transport_error(self) -> bool:
        return httpx is not None and isinstance(self.__cause__, httpx.TransportError)

    @property
    def retryable(self) -> bool:
        if self.http_status is not None:
            return self.http_status in (403, 412)
        return self._numeric() in RETRYABLE_CODES or self.transport_error

    @property
    def fatal(self) -> bool:
        return self._numeric() in FATAL_CODES

    @property
    def region_limited(self) -> bool:
        return self._numeric() in REGION_CODES


class BiliDownloadError(Exception):
    """播放地址下载失败（网络、HTTP 状态或文件体积）。"""

    def __init__(
        self,
        message: str,
        *,
        status: int | None = None,
        too_large: bool = False,
    ) -> None:
        self.status = status
        self.too_large = too_large
        super().__init__(message)


class BiliDownloadTimeout(BiliDownloadError):
    """分段下载和重试的总时间已耗尽。"""


@dataclass(frozen=True)
class MediaSegment:
    urls: tuple[str, ...]
    size: int | None


@dataclass(frozen=True)
class PlayInfo:
    segments: tuple[MediaSegment, ...]

    @property
    def total_size(self) -> int | None:
        total = 0
        for part in self.segments:
            if part.size is None:
                return None
            total += part.size
        return total

    @property
    def urls(self) -> tuple[str, ...]:
        """兼容单段调用方，禁止把不同分段混成一组备用地址。"""
        return self.segments[0].urls if len(self.segments) == 1 else ()


def _is_public_ip(address: str) -> bool:
    ip = ipaddress.ip_address(address)
    if isinstance(ip, ipaddress.IPv6Address) and ip.ipv4_mapped:
        ip = ip.ipv4_mapped
    return ip.is_global and not ip.is_multicast


def _is_media_url(url: str) -> bool:
    try:
        parts = urlsplit(url)
        host = (parts.hostname or "").rstrip(".")
        if (
            parts.scheme != "https"
            or parts.username is not None
            or parts.port not in (None, 443)
            or not host
            or "%" in host
        ):
            return False
    except ValueError:
        return False
    try:
        return _is_public_ip(host)
    except ValueError:
        # 只接受完整域名，排除本地名称与非标准数字地址。
        return (
            "." in host
            and not host.endswith((".localhost", ".local", ".internal"))
            and re.fullmatch(r"[a-z0-9.-]+\.[a-z][a-z0-9-]*", host) is not None
        )


def _media_origin(url: str) -> str:
    """日志只显示协议、主机和端口，省略路径、签名和认证信息。"""
    try:
        parts = urlsplit(url)
        host = parts.hostname or ""
        if parts.scheme in ("https", "http") and re.fullmatch(
            r"[a-z0-9.-]{1,253}", host
        ):
            port = f":{parts.port}" if parts.port is not None else ""
            return f"{parts.scheme}://{host}{port}"
    except ValueError:
        pass
    return "地址格式异常"


def _request_error(exc: Exception) -> str:
    """保留传输异常类型及系统错误码，避免输出完整 URL。"""
    detail = type(exc).__name__
    cause: BaseException | None = exc
    seen = set()
    while cause is not None and id(cause) not in seen:
        seen.add(id(cause))
        if isinstance(cause, OSError):
            if cause is exc:
                return f"{detail} errno={cause.errno}"
            return f"{detail} / {type(cause).__name__} errno={cause.errno}"
        cause = cause.__cause__
    return detail


class _DestinationError(ValueError):
    """请求或重定向的目的地址未通过校验。"""


async def _check_api_destination(request: Any) -> None:
    if not str(request.url).startswith("https://api.bilibili.com/"):
        raise _DestinationError("接口重定向到非官方地址")


async def _check_destination(request: Any, *, via_proxy: bool = False) -> None:
    """每次下载及重定向都检查目标。显式代理自行解析域名。"""
    url = str(request.url)
    if not _is_media_url(url):
        raise _DestinationError(f"请求地址未通过校验（{_media_origin(url)}）")
    if via_proxy:
        return
    addresses = await asyncio.get_running_loop().getaddrinfo(
        request.url.raw_host.decode("ascii"), 443, type=socket.SOCK_STREAM
    )
    if not addresses or not all(_is_public_ip(addr[4][0]) for addr in addresses):
        raise _DestinationError(f"CDN 解析到非公网地址（{_media_origin(url)}）")


def build_client(*, proxy: str, timeout: Any, media: bool = False) -> Any:
    """按配置创建 httpx 客户端；只认显式代理，不读取环境变量。"""
    if httpx is None:  # pragma: no cover - 正常环境不会走到
        raise RuntimeError("缺少 httpx，无法使用 B 站官方接口")
    check = (
        partial(_check_destination, via_proxy=bool(proxy))
        if media else _check_api_destination
    )
    options: dict[str, Any] = {
        "timeout": timeout,
        "follow_redirects": True,
        "event_hooks": {"request": [check]},
        "trust_env": False,
        "headers": {"Accept-Encoding": "identity"},
    }
    if proxy:
        try:
            return httpx.AsyncClient(proxy=proxy, **options)
        except TypeError:  # httpx < 0.26 使用 proxies
            return httpx.AsyncClient(proxies=proxy, **options)
    return httpx.AsyncClient(**options)


async def _get_json(
    client: Any,
    url: str,
    *,
    params: Mapping[str, Any] | None = None,
    headers: Mapping[str, str] | None = None,
    stage: str,
) -> dict[str, Any]:
    try:
        response = await client.get(url, params=params, headers=headers)
    except _DestinationError as exc:
        raise BiliApiError(None, str(exc), stage=stage) from exc
    except Exception as exc:
        raise BiliApiError(None, f"请求异常 {_request_error(exc)}", stage=stage) from exc

    status = int(getattr(response, "status_code", 0) or 0)
    if status != 200:
        raise BiliApiError(status, stage=stage, http_status=status)

    try:
        payload = response.json()
    except Exception as exc:
        raise BiliApiError(None, "返回内容不是 JSON", stage=stage) from exc
    if not isinstance(payload, dict):
        raise BiliApiError(None, "返回结构异常", stage=stage)

    code = payload.get("code")
    if code not in (0, "0"):
        raise BiliApiError(code, "接口返回异常业务码", stage=stage)

    data = payload.get("data")
    return data if isinstance(data, dict) else {}


async def fetch_video(
    client: Any,
    bvid: str,
    *,
    headers: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """获取视频元数据（标题、时长、封面和分P信息）。"""
    return await _get_json(
        client,
        VIEW_URL,
        params={"bvid": bvid},
        headers=headers,
        stage="获取视频信息",
    )


async def fetch_play_info(
    client: Any,
    bvid: str,
    cid: int,
    *,
    headers: Mapping[str, str] | None = None,
) -> PlayInfo:
    """取 html5 播放接口的直链，附带备用 CDN 地址与文件体积。"""
    data = await _get_json(
        client,
        PLAYURL_URL,
        params={
            "bvid": bvid,
            "cid": cid,
            "qn": 16,
            "type": "mp4",
            "platform": "html5",
        },
        headers=headers,
        stage="获取播放地址",
    )

    items = data.get("durl")
    if not isinstance(items, list) or not items:
        raise BiliApiError(None, "播放接口未返回有效的 durl", stage="获取播放地址")

    segments: dict[int, MediaSegment] = {}
    for index, item in enumerate(items, 1):
        if not isinstance(item, dict):
            raise BiliApiError(None, "分段信息不完整", stage="获取播放地址")
        try:
            order = int(item.get("order", index))
        except (TypeError, ValueError, OverflowError):
            order = 0
        if not 1 <= order <= len(items) or order in segments:
            raise BiliApiError(None, "分段序号异常", stage="获取播放地址")

        candidates = [item.get("url")]
        backups = item.get("backup_url")
        if isinstance(backups, list):
            candidates.extend(backups)
        urls: list[str] = []
        rejected: list[str] = []
        for candidate in candidates:
            if not isinstance(candidate, str):
                continue
            url = candidate.strip()
            if not url:
                continue
            if url.startswith("//"):
                url = "https:" + url
            elif url.startswith("http://"):
                url = "https://" + url.removeprefix("http://")
            if _is_media_url(url):
                if url not in urls:
                    urls.append(url)
            elif len(rejected) < 3:
                rejected.append(_media_origin(url))
        if not urls:
            reason = "地址为空"
            if rejected:
                reason = "CDN 地址未通过校验 " + ", ".join(rejected)
            raise BiliApiError(None, f"第 {order} 段 {reason}", stage="获取播放地址")
        try:
            size = int(item.get("size") or 0)
        except (TypeError, ValueError, OverflowError):
            size = 0
        segments[order] = MediaSegment(tuple(urls), size if size > 0 else None)
    return PlayInfo(tuple(segments[order] for order in sorted(segments)))


async def fetch_buvid(
    client: Any,
    *,
    headers: Mapping[str, str] | None = None,
) -> dict[str, str]:
    """取匿名设备指纹 Cookie，不涉及用户账号登录。"""
    data = await _get_json(
        client,
        BUVID_URL,
        headers=headers,
        stage="获取设备指纹",
    )
    values: dict[str, str] = {}
    for key, name in (("b_3", "buvid3"), ("b_4", "buvid4")):
        value = str(data.get(key) or "").strip()
        if value:
            values[name] = value
    return values


async def download_media(
    client: Any,
    urls: Sequence[str],
    dest: Path,
    *,
    headers: Mapping[str, str] | None = None,
    max_bytes: int,
    deadline: float,
    expected_size: int | None = None,
) -> int:
    """依次尝试直链与备用地址，成功返回写入字节数。"""
    last: BiliDownloadError | None = None
    for url in urls:
        remaining = deadline - time.monotonic() if deadline else None
        if remaining is not None and remaining <= 0:
            raise BiliDownloadTimeout("下载超时，请稍后重试")
        try:
            return await asyncio.wait_for(
                _download_one(
                    client,
                    url,
                    dest,
                    headers=headers,
                    max_bytes=max_bytes,
                    deadline=deadline,
                    expected_size=expected_size,
                ),
                timeout=remaining,
            )
        except asyncio.TimeoutError as exc:
            raise BiliDownloadTimeout("下载超时，请稍后重试") from exc
        except BiliDownloadError as exc:
            last = exc
            if exc.too_large or isinstance(exc, BiliDownloadTimeout):
                raise
    raise last or BiliDownloadError("没有可用的播放地址")


async def _download_one(
    client: Any,
    url: str,
    dest: Path,
    *,
    headers: Mapping[str, str] | None,
    max_bytes: int,
    deadline: float,
    expected_size: int | None = None,
) -> int:
    part = dest.with_name(dest.name + ".part")
    written = 0
    try:
        async with client.stream("GET", url, headers=headers) as response:
            status = int(getattr(response, "status_code", 0) or 0)
            if status != 200:
                raise BiliDownloadError(f"CDN 返回 HTTP {status}", status=status)

            content_type = response.headers.get("Content-Type", "").lower()
            if content_type.startswith(("text/", "application/json")):
                raise BiliDownloadError("CDN 未返回媒体文件")

            total = _content_length(response)
            if total is not None and total > max_bytes:
                raise BiliDownloadError(
                    f"源文件 {_format_mb(total)} 超过 {_format_mb(max_bytes)} 上限",
                    too_large=True,
                )

            with open(part, "wb") as handle:
                async for chunk in response.aiter_bytes(CHUNK_SIZE):
                    if not chunk:
                        continue
                    written += len(chunk)
                    if written > max_bytes:
                        raise BiliDownloadError(
                            f"源文件超过 {_format_mb(max_bytes)} 上限",
                            too_large=True,
                        )
                    if deadline and time.monotonic() > deadline:
                        raise BiliDownloadTimeout("下载超时，请稍后重试")
                    handle.write(chunk)

        if written <= 0:
            raise BiliDownloadError("下载到的文件为空")
        if (total and written != total) or (expected_size and written != expected_size):
            raise BiliDownloadError("下载的文件大小与分段信息不符")
        os.replace(part, dest)
        return written
    except BiliDownloadError:
        raise
    except _DestinationError as exc:
        raise BiliDownloadError(str(exc)) from exc
    except Exception as exc:
        raise BiliDownloadError(f"下载中断（{_request_error(exc)}）") from exc
    finally:
        _remove_quietly(part)


def _content_length(response: Any) -> int | None:
    headers = getattr(response, "headers", None)
    if headers is None:
        return None
    try:
        raw = headers.get("Content-Length")
    except Exception:
        return None
    try:
        value = int(raw)
    except (TypeError, ValueError):
        return None
    return value if value > 0 else None


def _format_mb(size: int) -> str:
    return f"{size / 1024 / 1024:.1f}MB"


def _remove_quietly(path: Path) -> None:
    try:
        path.unlink(missing_ok=True)
    except OSError:
        pass
