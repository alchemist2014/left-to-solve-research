#!/bin/sh
set -eu
base=$(CDPATH= cd -- "$(dirname "$0")" && pwd)/k5-triples-dec12
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
    --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
    --ro-bind "$base.cpp" /front.cpp --ro-bind "$base.py" /back.py \
    --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin \
    --chdir /tmp /usr/bin/sh -ec \
    'g++ -std=c++17 -pedantic -Wall -Wextra -O3 -ftrapv /front.cpp -o /tmp/front
     ./front > counts.txt
     python3 -I /back.py'
