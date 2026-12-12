#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/labels" "$tmp/first" "$tmp/initial" "$tmp/second" "$tmp/relaxed" "$tmp/log"; rmdir "$tmp"' EXIT
sh independent.sh > "$tmp/labels"
cmp "$tmp/labels" list.csv
test "$(wc -l < list.csv)" = 15834
sh six.sh "${1:-1}" > "$tmp/first" 2> "$tmp/log"
cmp "$tmp/first" six.csv
cmp "$tmp/log" six.log
tail -n +2 "$tmp/first" | cut -d, -f1-4 > "$tmp/initial"
cmp "$tmp/initial" "$tmp/labels"
echo "Primary search and independent labels agree."
sh search.sh 0 15834 1 > "$tmp/second"
cmp "$tmp/second" all.csv
sh relaxed.sh 0 15834 1 > "$tmp/relaxed"
cmp "$tmp/relaxed" relaxed.csv
for f in "$tmp/second" "$tmp/relaxed"; do
 awk -F, 'NF!=6 || $1!=NR-1 || $6!=0 {exit 1} END {if(NR!=15834)exit 1}' "$f"
done
echo "Second and relaxed searches reproduced, no surviving set."
