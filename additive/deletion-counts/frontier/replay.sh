#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -f "$d/word" "$d/norm" "$d/all"; rmdir "$d"' EXIT
check() {
    name=$1
    sh "$name/labels.sh" > "$d/word"
    cmp "$name/list.csv" "$d/word"
    sh norm/run.sh "$2" > "$d/norm"
    cmp "$name/list.csv" "$d/norm"
    echo "$name label methods passed"
    sh "$name/run.sh" > "$d/all"
    cmp "$name/all.csv" "$d/all"
    awk -F, -v need="$3" -v calls="$4" '
        NR == FNR { if (NF != 4) bad=1; a[FNR]=$1 "," $2 "," $3; rows=FNR; next }
        NF != 6 || $1 != FNR-1 || a[FNR] != ($2 "," $3 "," $4) || $6 != "0" { bad=1 }
        { total+=$5 }
        END { if (bad || FNR != need || rows != need || total != calls) exit 1 }
    ' "$name/list.csv" "$d/all"
    echo "$name ($3 triples) search passed"
}
check seven 17 21731 563878045
check eight 20 52789 1612102199
