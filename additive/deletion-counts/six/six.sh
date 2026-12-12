#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
 --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
 --ro-bind "$dir/six.cpp" /src.cpp --proc /proc --dev /dev --tmpfs /tmp \
 --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp /bin/sh -ec \
 'g++ -std=c++17 -O3 -Wall -Wextra -pedantic -pthread -ftrapv /src.cpp -o /tmp/six
  /tmp/six "$1"' run "${1:-1}"
