#!/usr/bin/env bash
# Run the callback checker on all graphs on k vertices (k <= 10) or on all dense graphs (k = 11)
# and compare with ../expected_counts.tsv.
#   ./run_order.sh k [jobs]
# The generation is split into `jobs` residue classes run in parallel (one class when jobs = 1).
# Exit status 0 if and only if the summed counts match.
set -euo pipefail
cd "$(dirname "$0")"
k=${1:?usage: run_order.sh k [jobs]}
jobs=${2:-1}
[ -x ./check ] || ./build.sh
C=$((k * (k - 1) / 2)); mmin=$((C / 2 + 1))
range=""; [ "$k" -ge 11 ] && range="$mmin:$C"
out=out/k$k; rm -rf "$out"; mkdir -p "$out"
start=$(date +%s)
if [ "$jobs" -le 1 ]; then
  ./check -q "$k" $range > "$out/c0.txt" 2> "$out/c0.err"
else
  pids=()
  for r in $(seq 0 $((jobs - 1))); do
    ./check -q "$k" $range "$r/$jobs" > "$out/c$r.txt" 2> "$out/c$r.err" &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
fi
end=$(date +%s)
python3 -I - "$k" "$out" "$((end - start))" "$range" "$jobs" <<'PYEOF'
import sys, pathlib
k, out, secs, ranged = int(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3], bool(sys.argv[4])
keys = ["generated", "dense", "positive_tight", "zero_tight", "violations"]
tot = dict.fromkeys(keys, 0); lines = []
classes = []
if k == 11 and int(sys.argv[5]) == 4:
    recorded = pathlib.Path("results/order11.txt").read_text().splitlines()
    classes = [dict(x.split("=") for x in l.split()) for l in recorded if l.startswith("generated=")]
    if len(classes) != 4:
        sys.exit("expected four recorded classes at order 11")
for c in range(max(1, int(sys.argv[5]))):
    f = out / f"c{c}.txt"
    report = f.read_text().splitlines()
    if sum(l.startswith("generated=") for l in report) != 1:
        sys.exit(f"incomplete summary: {f}")
    errors = f.with_suffix(".err").read_text()
    if errors:
        sys.exit(f"unexpected diagnostics in {f}: {errors}")
    for line in report:
        if line.startswith("generated="):
            kv = dict(x.split("=") for x in line.split())
            if classes and any(kv[key] != classes[c][key] for key in keys):
                sys.exit(f"class {c}/4 differs: {line}, recorded {classes[c]}")
            for key in keys: tot[key] += int(kv[key])
        elif line.startswith("tight"):
            lines.append(line)
row = {int(r[0]): r for r in (l.split("\t") for l in pathlib.Path("../expected_counts.tsv").read_text().splitlines() if l[:1].isdigit())}[k]
want = dict(generated=int(row[2]) if ranged else int(row[1]), dense=int(row[2]), violations=int(row[3]),
            positive_tight=int(row[4]), zero_tight=int(row[5]))
ok = tot == want
for l in lines: print("  " + l)
print(f"callback checker k={k}: " + " ".join(f"{key}={tot[key]}" for key in keys) + f" wall={secs}s -> {'OK' if ok else 'MISMATCH'}")
if not ok:
    print(f"  expected {want}"); sys.exit(1)
PYEOF
