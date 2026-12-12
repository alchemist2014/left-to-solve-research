#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
    --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
    --ro-bind "$dir" /check --ro-bind "$dir/../filter.json" /filter.json \
    --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp \
    /bin/sh -ec '
        python3 -I /check/small.py > small.json
        diff -u /check/small.json small.json
        python3 -I /check/four.py > four.json
        diff -u /check/four.json four.json
        python3 -I /check/check.py'
