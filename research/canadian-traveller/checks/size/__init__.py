"""Reproducible checks for size.tex. All require Python assertions."""

if not __debug__:
    raise RuntimeError("Run size checks with assertions enabled")
