#!/bin/sh
# Build the residual census: residual_stability_census.cpp is linked into nauty's geng as its
# prune, pre-prune and output callbacks, so ./check takes geng's arguments. Run ../fetch_nauty.sh first.
set -eu
cd "$(dirname "$0")"
src=$(pwd)/residual_stability_census.cpp
out=$(pwd)/check
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd ../nauty2_8_9
${CC:-cc} -O3 -DMAXN=WORDSIZE -DWORDSIZE=32 -DGENG_MAIN=generate -DPRUNE=prune -DPREPRUNE=pre \
    -DOUTPROC=discard -c geng.c -o "$tmp/geng.o"
${CXX:-c++} -O3 -std=c++17 "$src" "$tmp/geng.o" \
    gtoolsW.o nautyW1.o nautilW1.o naugraphW1.o schreier.o naurng.o -o "$out"
