#!/usr/bin/env bash
# Run the census checker on order k (3 <= k <= 11) with the same geng arguments and residue
# classes as the recorded run, compare every output byte for byte with results/slices.json,
# and compare the summed counts with ../expected_counts.tsv.
#   ./run_order.sh k [jobs]
# Recorded generation: k = 3..7 all graphs, k = 8, 9 the dense edge range in one stream,
# k = 10 the dense range in 4 classes, k = 11 the dense range in 32 classes.
set -euo pipefail
cd "$(dirname "$0")"
k=${1:?usage: run_order.sh k [jobs]}
jobs=${2:-1}
[ "$k" -ge 3 ] && [ "$k" -le 11 ] || { echo "census checker: k must be 3..11" >&2; exit 2; }
[ -x ./scan ] || ./build.sh
C=$((k * (k - 1) / 2)); mmin=$((C / 2 + 1))
case $k in 10) s=4 ;; 11) s=32 ;; *) s=1 ;; esac
out=out/k$k; rm -rf "$out"; mkdir -p "$out"
start=$(date +%s)
if [ "$k" -le 7 ]; then
  ./scan "$k" > "$out/$k.0" 2> /dev/null
elif [ "$s" -eq 1 ]; then
  ./scan "$k" "$mmin:$C" > "$out/$k.0" 2> /dev/null
else
  seq 0 $((s - 1)) | xargs -P "$jobs" -I{} sh -c "./scan $k $mmin:$C {}/$s > $out/$k.{} 2> /dev/null"
fi
end=$(date +%s)
python3 -I - "$k" "$s" "$out" "$((end - start))" <<'PYEOF'
import json, sys, pathlib
k, s, out, secs = int(sys.argv[1]), int(sys.argv[2]), pathlib.Path(sys.argv[3]), sys.argv[4]
raw = json.loads(pathlib.Path("results/slices.json").read_text())
same = all((out / f"{k}.{c}").read_text().splitlines() == raw[f"{k}.{c}"] for c in range(s))
viol = tight = dense = 0
for c in range(s):
    lines = (out / f"{k}.{c}").read_text().splitlines()
    cnt = [l for l in lines if l.startswith("counts ")][0].split()
    viol += int(cnt[1]); tight += int(cnt[2])
    hists = [l for l in lines if l.startswith("hist ")]
    dense += sum(map(int, hists[1].split()[1:]))       # second hist line: dense graphs
row = {int(r[0]): r for r in (l.split("\t") for l in pathlib.Path("../expected_counts.tsv").read_text().splitlines() if l[:1].isdigit())}[k]
ok = same and (dense, viol, tight) == (int(row[2]), int(row[3]), int(row[4]))
print(f"census checker k={k}: dense={dense} violations={viol} tight_positive={tight} "
      f"outputs {'identical to' if same else 'DIFFERENT from'} results/slices.json wall={secs}s -> {'OK' if ok else 'MISMATCH'}")
sys.exit(0 if ok else 1)
PYEOF
