"""The one place tools/ opens a URL (Python 3.12+, stdlib only): https only.

Callers pass fixed https://api.github.com URLs or a storage redirect GitHub returned; this
refuses any other scheme (file:, http:, custom) instead of trusting every caller to check.
"""

from __future__ import annotations

import urllib.request
from http.client import HTTPResponse
from typing import Any


def _check(url: str) -> None:
    if not url.startswith("https://"):
        raise ValueError(f"refusing non-https URL {url[:40]!r}")


def request(
    url: str,
    headers: dict[str, str],
    data: bytes | None = None,
    method: str | None = None,
) -> urllib.request.Request:
    _check(url)
    return urllib.request.Request(url, data=data, headers=headers, method=method)  # noqa: S310


def urlopen(
    req: str | urllib.request.Request,
    timeout: float,
    opener: urllib.request.OpenerDirector | None = None,
) -> HTTPResponse:
    _check(req.full_url if isinstance(req, urllib.request.Request) else req)
    if opener is not None:
        resp: Any = opener.open(req, timeout=timeout)
    else:
        resp = urllib.request.urlopen(req, timeout=timeout)  # noqa: S310 - scheme checked above
    return resp  # type: ignore[no-any-return]
