#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --ro-bind "$dir" /research --proc /proc --dev /dev --tmpfs /tmp --clearenv --chdir /tmp /usr/bin/python3 -IB /research/verify.py
