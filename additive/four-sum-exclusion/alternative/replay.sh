#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --unshare-all --die-with-parent --new-session --clearenv --setenv PATH /usr/bin:/bin \
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 --tmpfs /tmp \
  --ro-bind "$dir" /src --dev /dev --proc /proc --chdir /tmp /bin/sh -ec '
    ulimit -t 200
    /usr/bin/python3 -I /src/families.py >cases
    g++ -std=c++17 -Wall -Wextra -Wpedantic -Werror -ftrapv -O3 /src/probe.cpp -o /tmp/probe
    /tmp/probe <cases >rows
    /usr/bin/python3 -I /src/check.py cases rows >&2
    /usr/bin/python3 -I /src/last.py >&2
    cat rows'
