"""Run the deterministic audit from the repository root."""

import json

from .compare import run


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
