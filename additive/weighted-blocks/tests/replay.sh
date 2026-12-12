#!/bin/sh
set -eu
dir=$(cd "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --die-with-parent --unshare-all \
 --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib \
 --symlink usr/lib64 /lib64 --tmpfs /tmp --proc /proc --dev /dev \
 --ro-bind "$dir" /code --chdir /code --clearenv --setenv PATH /usr/bin:/bin \
 /bin/sh -eu -c 'python3 -I experiment.py > /tmp/observed.json; cmp results.json /tmp/observed.json; echo "All finite checks reproduced."'
