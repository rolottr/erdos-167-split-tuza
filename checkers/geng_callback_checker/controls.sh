#!/usr/bin/env bash
# Planted-violation tests for the callback checker.
# 1. DBTL_MUTANT=1 tests tau_bip <= nu_3 instead of tau_bip <= 2 nu_3. On K4 (tau_bip = 2, nu_3 = 1)
#    this weaker-than-needed inequality fails, so the checker must report exactly one violation.
# 2. DBTL_ALL=1 also checks sparse graphs, where DBTL is not claimed and fails (for example C5:
#    tau_bip = 1, nu_3 = 0). Expected (positive_tight, zero_tight, violations) for k = 3..7.
set -euo pipefail
cd "$(dirname "$0")"
[ -x ./check ] || ./build.sh
fail=0
got=$(DBTL_MUTANT=1 ./check -q 4 6:6 2>/dev/null | grep '^generated=')
echo "K4 with multiplier 1: $got"
[ "$got" = "${got/violations=1 /}" ] && { echo "  expected violations=1"; fail=1; }
expect=( "" "" "" "0 3 0" "1 7 0" "3 13 1" "11 35 3" "56 88 19" )
for k in 3 4 5 6 7; do
  line=$(DBTL_ALL=1 ./check -q "$k" 2>/dev/null | grep '^generated=')
  got=$(echo "$line" | sed -E 's/.*positive_tight=([0-9]+) zero_tight=([0-9]+) violations=([0-9]+).*/\1 \2 \3/')
  echo "all graphs k=$k: (positive_tight zero_tight violations) = ($got), expected (${expect[$k]})"
  [ "$got" = "${expect[$k]}" ] || fail=1
done
[ $fail -eq 0 ] && echo "callback checker controls OK" || { echo "callback checker controls FAILED"; exit 1; }
