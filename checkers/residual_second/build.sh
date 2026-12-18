#!/bin/bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
nauty=$(cd "$1" && pwd)
cc -O3 -march=native -DMAXN=WORDSIZE -DWORDSIZE=32 -DGENG_MAIN=run_geng -DPRUNE=prefix -DOUTPROC=receive -I"$nauty" -c "$nauty/geng.c" -o residual_geng.o
c++ -O3 -march=native -std=c++17 -DLINK_GENG "$src/residual.cpp" residual_geng.o "$nauty"/{gtoolsW,nautyW1,nautilW1,naugraphW1,schreier,naurng}.o -o run
c++ -O3 -march=native -std=c++17 "$src/residual.cpp" -o residual
c++ -O3 -march=native -std=c++17 "$src/reference.cpp" -o reference
