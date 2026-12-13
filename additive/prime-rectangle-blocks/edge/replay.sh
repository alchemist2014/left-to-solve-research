#!/bin/sh
set -eu
dir=$(cd "$(dirname "$0")" && pwd)
old=${2:-"$dir/../crt/remaining.json"}
exec nice -n 19 bwrap --die-with-parent --unshare-all \
 --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib \
 --symlink usr/lib64 /lib64 --tmpfs /tmp --proc /proc --dev /dev \
 --ro-bind "$dir" /code --ro-bind "$old" /crt/remaining.json --chdir /code \
 --clearenv --setenv PATH /usr/bin:/bin \
 /bin/sh -eu -c 'if [ "${1-}" = "--print" ]; then exec python3 -I check.py; fi
 python3 -I check.py > /tmp/observed
 cmp results.json /tmp/observed
 echo "All critical square checks reproduced."' replay "$@"
