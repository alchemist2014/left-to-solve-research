"""Assemble one file for offline use. No network, uploads or server."""
import argparse
from base64 import b64encode
from hashlib import sha256
from pathlib import Path
from html import escape
import re

from .verify import checked_bytes
from .derive import packed


HERE = Path(__file__).resolve().parent
FONTS = {
    400: ("Lato-Regular.ttf", "6f6940be0835c3ddec9199e5fc42be4cbc61ebcfd58c623fdf719366253f1780"),
    900: ("Lato-Black.ttf", "4ed66fa3928ae769205635c916b4f9e6a63f6a77f5d9693ac31a83d0d96ae1ef"),
}


def resource(name):
    return (HERE/name).read_text(encoding="utf-8")


def embedded(folder):
    if folder is None:
        return {}
    result = {}
    for weight, (name, expected) in FONTS.items():
        raw = (folder/name).read_bytes()
        if sha256(raw).hexdigest() != expected:
            raise ValueError("Use original fonts or omit --fonts for a local fallback.")
        result[weight] = b64encode(raw).decode("ascii")
    return result


def html(data, fonts):
    code = "\n".join(resource(f) for f in ("map.js", "compare.js", "ui.js"))
    digest = b64encode(sha256(code.encode("utf-8")).digest()).decode("ascii")
    faces = "".join(
        f"@font-face{{font-family:Atlas;src:url(data:font/ttf;base64,{raw}) "
        f"format('truetype');font-weight:{weight};font-display:swap}}\n"
        for weight, raw in fonts.items())
    fields = dict(CODE=code, SHA=digest, STYLE=faces+resource("style.css")+resource("compare.css"),
                  PLANNING=resource("planning.html"), COMPARISON=resource("comparison.html"),
                  LICENCE=escape(resource("LATO.txt")) if fonts else "",
                  DATA=packed(data))
    return re.sub(r"\[\[([A-Z]+)\]\]", lambda m: fields[m[1]], resource("frame.html"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("data", type=Path)
    p.add_argument("html", type=Path)
    p.add_argument("--fonts", type=Path)
    args = p.parse_args()
    result = html(checked_bytes(args.data.read_bytes()), embedded(args.fonts))
    args.html.write_bytes(result.encode("utf-8"))
    print("Local atlas", args.html.name, args.html.stat().st_size, "bytes")


if __name__ == "__main__":
    main()
