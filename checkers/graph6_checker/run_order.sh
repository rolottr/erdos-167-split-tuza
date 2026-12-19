#!/usr/bin/env bash
# Run the graph6 checker on every dense graph on k vertices and compare with the expected tables.
#   ./run_order.sh k [jobs]
# Dense graphs on k vertices are streamed by `geng -q k mmin:C` with C = k(k-1)/2, mmin = floor(C/2)+1.
# The stream is split into residue classes r/s (s = 1 for k <= 9, 6 for k = 10, 32 for k = 11,
# the splits used for the recorded stream checksums) and the classes run `jobs` at a time.
# Exit status 0 if and only if the summed counts, the tau_bip histogram and the stream checksums
# all match.
set -euo pipefail
cd "$(dirname "$0")"
k=${1:?usage: run_order.sh k [jobs]}
jobs=${2:-1}
GENG=../nauty2_8_9/geng
[ -x "$GENG" ] || { echo "run ../fetch_nauty.sh first" >&2; exit 2; }
[ -x ./dbtl_check ] || ./build.sh
sha256() { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d' ' -f1; }
export -f sha256

C=$((k * (k - 1) / 2)); mmin=$((C / 2 + 1))
case $k in 10) s=6 ;; 11) s=32 ;; *) s=1 ;; esac
out=out/k$k; rm -rf "$out"; mkdir -p "$out"
start=$(date +%s)
if [ "$k" -le 1 ]; then
  printf 'SUMMARY total_read=0 dense=0 violations=0 tight=0 tight_nonzero=0 max_tau_bip=0 pack_nodes=0\nTAU_HIST\n' > "$out/c0.sum"
else
  run_class() {  # $1 = class index
    set -euo pipefail  # xargs starts a fresh shell
    local k=$2 range=$3 s=$4 out=$5 geng=$6 res=""
    [ "$s" -gt 1 ] && res="$1/$s"
    local fifo="$out/c$1.fifo"; mkfifo "$fifo"
    sha256 < "$fifo" > "$out/c$1.sha" &
    local hash_pid=$!
    "$geng" -q "$k" "$range" $res | tee "$fifo" | ./dbtl_check -t > "$out/c$1.sum"
    wait "$hash_pid"
    rm -f "$fifo"
  }
  export -f run_class
  seq 0 $((s - 1)) | xargs -P "$jobs" -I{} bash -c "run_class {} $k $mmin:$C $s $out $GENG"
fi
end=$(date +%s)

python3 -I - "$k" "$s" "$out" "$((end - start))" <<'PYEOF'
import re, sys, pathlib
k, s, out, secs = int(sys.argv[1]), int(sys.argv[2]), pathlib.Path(sys.argv[3]), sys.argv[4]
here = pathlib.Path(".")
tot = dict(dense=0, violations=0, tight=0, tight_nonzero=0); mx = 0; hist = {}; tights = []
for c in range(s):
    f = out / f"c{c}.sum"
    lines = f.read_text().splitlines()
    if sum(l.startswith("SUMMARY ") for l in lines) != 1 or sum(l.startswith("TAU_HIST") for l in lines) != 1:
        sys.exit(f"incomplete summary: {f}")
    for line in lines:
        if line.startswith("SUMMARY"):
            kv = dict(x.split("=") for x in line.split()[1:])
            if kv["total_read"] != kv["dense"] or int(kv["violations"]):
                sys.exit(f"unexpected counts in {f}: {line}")
            for key in tot: tot[key] += int(kv[key])
            mx = max(mx, int(kv["max_tau_bip"]))
        elif line.startswith("TAU_HIST"):
            for x in line.split()[1:]:
                a, b = map(int, x.split(":")); hist[a] = hist.get(a, 0) + b
        elif line.startswith(("TIGHT", "VIOLATION")):
            tights.append(line)
row = [l.split("\t") for l in (here / "../expected_counts.tsv").read_text().splitlines() if l[:1].isdigit()]
exp = {int(r[0]): r for r in row}[k]
want = dict(dense=int(exp[2]), violations=int(exp[3]), tight=int(exp[4]) + int(exp[5]), tight_nonzero=int(exp[4]))
got_hist = " ".join(f"{a}:{hist[a]}" for a in sorted(hist))
want_hist = ""
for l in (here / "../expected_tau_hist.txt").read_text().splitlines():
    if l.startswith(f"k={k} "): want_hist = l.split(" ", 1)[1]
ok = tot == want and got_hist == want_hist and (exp[6] == "-" or mx == int(exp[6]))
# stream checksums
recorded = {}
for l in (here / "results/SHA256_geng_streams.txt").read_text().splitlines():
    m = re.match(r"([0-9a-f]{64})\s+k=(\d+) geng -q \S+ \S+(?: (\d+)/\d+)?", l)
    if m and int(m.group(2)) == k: recorded[int(m.group(3) or 0)] = m.group(1)
sha_ok = True
if k >= 2:
    for c in range(s):
        got = (out / f"c{c}.sha").read_text().strip()
        if recorded.get(c) != got: sha_ok = False
for line in tights: print("  " + line)
print(f"graph6 checker k={k}: dense={tot['dense']} violations={tot['violations']} "
      f"tight={tot['tight']} tight_nonzero={tot['tight_nonzero']} max_tau_bip={mx} "
      f"streams={'sha256 match' if sha_ok else 'SHA256 MISMATCH'} wall={secs}s "
      f"-> {'OK' if ok and sha_ok else 'MISMATCH'}")
if not (ok and sha_ok):
    print(f"  expected {want} hist {want_hist}\n  got      {tot} hist {got_hist}")
    sys.exit(1)
PYEOF
