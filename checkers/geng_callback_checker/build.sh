#!/bin/sh
# Build the callback checker: check.c is linked into nauty's geng as its output procedure,
# so ./check takes geng's arguments. Run ../fetch_nauty.sh first.
set -eu
cd "$(dirname "$0")"
src=$(pwd)/check.c
out=$(pwd)/check
cd ../nauty2_8_9
${CC:-cc} -O3 -I. -DMAXN=WORDSIZE -DWORDSIZE=32 \
    -DOUTPROC=check_graph -DSUMMARY=summary "$src" geng.c \
    gtoolsW.o nautyW1.o nautilW1.o naugraphW1.o schreier.o naurng.o -o "$out"
