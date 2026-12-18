#!/bin/bash
set -euo pipefail
export LC_ALL=C
tools=${1:?nauty directory}
mkdir -p logs/controls
for n in 5 6 7 8 9; do
    prefix=logs/controls/n$n
    { "$tools/geng" -q "$n" | ./reference > "$prefix.brute"; } 2> "$prefix.brute.log"
    ./run "$n" 0 "$((n*n/4))" 0/1 0 0 0 35 > "$prefix.pruned" 2> "$prefix.pruned.log"
    for src in brute pruned; do
        awk '{print $1}' "$prefix.$src" | "$tools/labelg" -q | sort -u > "$prefix.$src.iso"
    done
    cmp "$prefix.brute.iso" "$prefix.pruned.iso"
    wc -l < "$prefix.brute.iso" > "$prefix.count"
done
./run 5 0 6 0/1 5 0 0 35 > logs/controls/planted.out 2> logs/controls/planted.log
test "$(cat logs/controls/planted.out)" = "DUW 0 5"
# Exercise the deeper-packing and positive-threshold pruning rules.
prefix=logs/controls/deep
{ "$tools/geng" -q 9 | ./reference 15 4 4 35 > "$prefix.brute"; } 2> "$prefix.brute.log"
./run 9 0 20 0/1 15 4 4 35 > "$prefix.pruned" 2> "$prefix.pruned.log"
for src in brute pruned; do
    awk '{print $1}' "$prefix.$src" | "$tools/labelg" -q | sort -u > "$prefix.$src.iso"
done
cmp "$prefix.brute.iso" "$prefix.pruned.iso"
wc -l < "$prefix.brute.iso" > "$prefix.count"
for i in 0 1 2 3 4 5 6; do
    ./run 9 0 20 "$i/7" 0 0 0 35 > "logs/controls/split$i.out" 2> "logs/controls/split$i.log"
done
awk '{print $1}' logs/controls/split?.out | "$tools/labelg" -q | sort -u > logs/controls/split.iso
cmp logs/controls/split.iso logs/controls/n9.brute.iso
if [[ ${CHECK_SCORE_WINDOW:-0} == 1 ]]; then
    RESIDUAL_MAX_SCORE=16 ./run 9 0 20 0/1 15 4 4 35 > logs/controls/window.out 2> logs/controls/window.log
    awk '$3<=16{print $1}' logs/controls/deep.brute | "$tools/labelg" -q | sort -u > logs/controls/window.brute.iso
    awk '{print $1}' logs/controls/window.out | "$tools/labelg" -q | sort -u > logs/controls/window.iso
    cmp logs/controls/window.brute.iso logs/controls/window.iso
    for n in 8 9; do
        { "$tools/geng" -q "$n" | ./reference --cells > "logs/controls/independent$n"; } 2> "logs/controls/independent$n.log"
    done
fi
