#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin --ro-bind "$dir" /research --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp /usr/bin/sh -c 'g++ -O3 -march=native -std=c++17 /research/search.cpp -o /tmp/search && exec /usr/bin/timeout 455 /tmp/search "$@"' runner "$@"
