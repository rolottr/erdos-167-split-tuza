#!/bin/sh
# Build the graph6 checker. Needs only a C compiler. geng comes from ../fetch_nauty.sh.
set -eu
cd "$(dirname "$0")"
${CC:-cc} -O2 -o dbtl_check dbtl_check.c
