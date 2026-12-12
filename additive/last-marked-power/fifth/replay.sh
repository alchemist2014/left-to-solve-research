#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
    --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
    --ro-bind "$dir" /check --proc /proc --dev /dev --tmpfs /tmp \
    --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp /usr/bin/sh -ec '
    g++ -std=c++17 -O3 /check/enumerate.cpp -o /tmp/enumerate
    /tmp/enumerate > /tmp/leaves
    if [ "${1:-}" = "--leaves" ]; then cat /tmp/leaves; else python3 -I /check/verify.py /tmp/leaves; fi' run "$@"
