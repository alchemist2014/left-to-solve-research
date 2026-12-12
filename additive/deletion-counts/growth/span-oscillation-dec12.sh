#!/bin/sh
# Optional argument for direct comparison with growth/words.json.
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
if [ "$#" -eq 1 ]; then
  set -- --ro-bind "$1" /words.json
else
  [ "$#" -eq 0 ] || exit 2
fi
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
  --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
  --ro-bind "$dir/span-oscillation-dec12.py" /test.py "$@" \
  --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin \
  --chdir /tmp /usr/bin/python3 -I /test.py
