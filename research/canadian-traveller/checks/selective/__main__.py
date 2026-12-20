"""Run both exact numerical certificates. No network or third-party packages."""

import argparse
import json

from . import pairs, static


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--static", action="store_true", help="only the strategy with no count"
    )
    mode.add_argument("--public", action="store_true", help="only the strategy given k")
    parser.add_argument(
        "--direct",
        action="store_true",
        help="also evaluate all 105 terms individually at every public pair vertex",
    )
    args = parser.parse_args()
    if args.static and args.direct:
        parser.error("--direct requires the public certificate")
    out = {}
    if not args.public:
        out["count_free"] = static.check()
    if not args.static:
        out["public"] = pairs.check(every=args.direct)
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
