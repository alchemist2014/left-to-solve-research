#!/bin/sh
set -eu
cd "$(dirname "$0")"
testdir=$(mktemp -d)
trap 'rm -f "$testdir/alt" "$testdir/k4" "$testdir/graph" "$testdir/series" "$testdir/osc"; rmdir "$testdir"' EXIT
sh three/replay.sh
sh three/alternate.sh > "$testdir/alt"
diff -u three/alternate.txt "$testdir/alt"
echo 'k=3 alternate passed'
sh four/triple.sh > "$testdir/k4"
diff -u four/triple.json "$testdir/k4"
echo 'k=4 triple passed'
sh four/replay.sh
echo 'k=4 pair passed'
sh growth/replay.sh
echo 'growth passed'
sh four/graph/k4-pair-dec12.sh > "$testdir/graph"
diff -u four/graph/k4-pair-dec12.json "$testdir/graph"
sh four/graph/k4-pair-dec12.series.sh four/pair.json > "$testdir/series"
diff -u four/graph/k4-pair-dec12.series.txt "$testdir/series"
echo 'k=4 graph and generating series passed'
sh growth/span-oscillation-dec12.sh growth/words.json > "$testdir/osc"
diff -u growth/span-oscillation-dec12.json "$testdir/osc"
echo 'exact-span lattice calculations passed'
