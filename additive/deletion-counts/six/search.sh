#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --unshare-all --die-with-parent --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 --ro-bind "$dir" /code --tmpfs /tmp --proc /proc --dev /dev --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp /bin/sh -ec 'g++ -std=c++17 -O3 -pthread -Wall -Wextra /code/decision.cpp -o /tmp/a; exec timeout 270 /tmp/a "$@"' run "$@"
