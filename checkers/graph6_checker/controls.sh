#!/usr/bin/env bash
# Planted-violation tests and reference comparison for the graph6 checker.
# 1. With -a the checker also tests sparse graphs, where DBTL is not claimed and fails
#    (for example C5: tau_bip = 1, nu_3 = 0). It must report 0, 0, 1, 3, 19 violations at k = 3..7,
#    all of them sparse.
# 2. The planted graph C5 (graph6 "Dhc") must be reported as a violation.
# 3. On every graph with k = 3..7 (1,249 graphs, sparse ones included), the set of violations and
#    the set of non-trivial tight graphs must equal those computed by dbtl_reference.py, a slow
#    brute force (all 2^k vertex colourings, exact packing search) that shares no code with the C.
set -euo pipefail
cd "$(dirname "$0")"
GENG=../nauty2_8_9/geng
[ -x ./dbtl_check ] || ./build.sh
fail=0
echo "Dhc" | ./dbtl_check -a | grep -q '^VIOLATION Dhc ' && echo "planted C5: reported as a violation" \
  || { echo "planted C5: NOT reported"; fail=1; }
expect=( "" "" "" 0 0 1 3 19 )
for k in 3 4 5 6 7; do
  "$GENG" -q "$k" > "out_all$k.g6"
  ./dbtl_check -a -t < "out_all$k.g6" > "out_c$k.txt"
  python3 -I dbtl_reference.py < "out_all$k.g6" > "out_py$k.txt"
  if python3 -I - "$k" "${expect[$k]}" <<'PYEOF'
import sys
k, want = sys.argv[1], int(sys.argv[2])
c = open(f"out_c{k}.txt").read().splitlines()
cv = {l.split()[1] for l in c if l.startswith("VIOLATION")}
ct = {l.split()[1] for l in c if l.startswith("TIGHT")}
cdense = {l.split()[1] for l in c if l.startswith("VIOLATION") and " dense=1 " in l}
pv, pt = set(), set()
for l in open(f"out_py{k}.txt"):
    g, m, t, nu = l.split(); t, nu = int(t), int(nu)
    if t > 2 * nu: pv.add(g)
    if t == 2 * nu and t > 0: pt.add(g)
ok = cv == pv and ct == pt and len(cv) == want and not cdense
print(f"all graphs k={k}: violations C={len(cv)} reference={len(pv)} expected={want} (dense: {len(cdense)}), "
      f"non-trivial tight C={len(ct)} reference={len(pt)} -> {'OK' if ok else 'MISMATCH'}")
sys.exit(0 if ok else 1)
PYEOF
  then :; else fail=1; fi
  rm -f "out_all$k.g6" "out_c$k.txt" "out_py$k.txt"
done
[ $fail -eq 0 ] && echo "graph6 checker controls OK" || { echo "graph6 checker controls FAILED"; exit 1; }
