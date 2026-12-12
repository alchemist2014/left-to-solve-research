#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d)
trap 'rm -f "$scratch/alternative" "$scratch/line"; rmdir "$scratch"' EXIT
nice -n 19 bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib \
  --symlink usr/lib64 /lib64 --ro-bind "$PWD" /src --tmpfs /tmp \
  --proc /proc --dev /dev --clearenv --setenv PATH /usr/bin:/bin \
  --chdir /tmp /bin/sh -eu -c '
    python3 -I /src/cases.py > cases
    cmp cases /src/data/cases.txt
    g++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv /src/ball.cpp -o /tmp/ball
    ./ball < cases > results
    cmp results /src/data/ball.txt
    python3 -I /src/terminal.py > terminal
    cmp terminal /src/data/terminal.txt
    echo "Ball results and terminal potentials reproduced."
  '
sh verification/run.sh > "$scratch/line"
cmp "$scratch/line" verification/result.txt
cat "$scratch/line"
sh alternative/replay.sh > "$scratch/alternative"
cmp "$scratch/alternative" alternative/all-results.txt
nice -n 19 bwrap --unshare-all --die-with-parent --new-session \
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib \
  --symlink usr/lib64 /lib64 --ro-bind "$PWD" /src --tmpfs /tmp \
  --proc /proc --dev /dev --clearenv --setenv PATH /usr/bin:/bin \
  --chdir /src /usr/bin/python3 -I /src/compare.py
