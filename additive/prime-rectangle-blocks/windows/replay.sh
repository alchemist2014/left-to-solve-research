#!/bin/sh
set -eu
dir=$(cd "$(dirname "$0")" && pwd)
exec nice -n 19 bwrap --unshare-all --die-with-parent \
 --ro-bind /usr /usr --symlink usr/lib /lib --symlink usr/lib64 /lib64 --symlink usr/bin /bin \
 --ro-bind "$dir" /code --ro-bind "$dir/../vertical/results.json" /vertical/results.json --proc /proc --dev /dev --tmpfs /tmp --clearenv --setenv PATH /usr/bin:/bin \
 --chdir /code /bin/sh -eu -c '
 if [ "${1-}" = "--print" ]; then exec python3 -I check.py; fi
 if [ "${1-}" = "--survey" ]; then exec python3 -I local.py; fi
 python3 -I check.py > /tmp/result
 cmp /tmp/result results.json
 python3 -I local.py > /tmp/survey
 cmp /tmp/survey survey.json
 echo "All general window checks reproduced."' replay "$@"
