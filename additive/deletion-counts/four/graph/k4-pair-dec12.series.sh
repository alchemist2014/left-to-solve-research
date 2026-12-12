#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname "$0")" && pwd)/k4-pair-dec12
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
  --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
  --ro-bind "$p.series.py" /series.py --ro-bind "$p.json" /graph.json --ro-bind "$(realpath "$1")" /cone.json \
  --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp \
  /usr/bin/python3 -I /series.py /graph.json /cone.json
