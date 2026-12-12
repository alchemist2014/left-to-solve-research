#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
for name in ranks families weights
do
    nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
      --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
      --ro-bind "$dir/$name.py" /check.py --ro-bind "$dir/$name.json" /expected.json \
      --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin \
      --chdir /tmp /bin/sh -ec 'python3 -I /check.py > out; diff -u /expected.json out'
    echo "$name passed"
done
