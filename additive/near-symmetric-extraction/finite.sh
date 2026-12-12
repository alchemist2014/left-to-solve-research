#!/bin/sh
set -eu
base=finite
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
    --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
    --ro-bind "$dir/$base.py" /finite.py --ro-bind "$dir/$base.json" /expected.json \
    --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp \
    /bin/sh -ec 'python3 -I /finite.py > result.json; diff -u /expected.json result.json; cat result.json'
