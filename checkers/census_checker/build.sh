#!/bin/sh
# Build the census checker: dbtl_codex_check.cpp with -DCENSUS, linked to nauty's geng compiled
# with geng's main renamed, so ./scan takes geng's arguments. Run ../fetch_nauty.sh first.
# Same flags as at the source, except that -march=native is dropped.
set -eu
cd "$(dirname "$0")"
N=../nauty2_8_9
${CC:-cc} -O3 -DMAXN=WORDSIZE -DWORDSIZE=32 -DOUTPROC=visit -DGENG_MAIN=generate -I"$N" -c "$N/geng.c" -o callback.o
${CXX:-c++} -std=c++17 -DCENSUS -O3 -I"$N" dbtl_codex_check.cpp callback.o \
    "$N/gtoolsW.o" "$N/nautyW1.o" "$N/nautilW1.o" "$N/naugraphW1.o" "$N/schreier.o" "$N/naurng.o" -o scan
rm -f callback.o
