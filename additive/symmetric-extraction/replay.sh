#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
case "${1:-}" in
    '') program=check.py ;;
    --greedy) program=greedy.py ;;
    --exponents) program=exponents.py ;;
    *) exit 2 ;;
esac
exec nice -n 19 bwrap --die-with-parent --unshare-all --ro-bind /usr /usr \
    --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
    --ro-bind "$dir" /check --proc /proc --dev /dev --tmpfs /tmp \
    --clearenv --setenv PATH /usr/bin:/bin --chdir /tmp /usr/bin/python3 -I "/check/$program"
