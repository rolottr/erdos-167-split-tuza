#!/usr/bin/env bash
# Small-order control of the residual census at orders 9 and 10.
# The census prints every graph J with b > 2r and m - r at least S(n) - 1, where S(n) = floor((n-1)^2 / 4) + 1,
# as one line "graph6 n m b r S(n) - m + r", one graph per isomorphism class, in four residue classes.
# 1. Up to isomorphism (canonical labels from nauty labelg), the graphs of each order must be exactly
#    the rows of residual_near_extremals.txt at that order, with the same m, b and r:
#    12 graphs at order 9, 25 at order 10. The stored labels are not the census's own labels.
# 2. No listed graph may violate the residual statement R(n): 2 (m - r) > n (n - 1) / 2 must imply b <= 2r.
#    The census printed them because b > 2r, so each must have 2 (m - r) <= n (n - 1) / 2.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
[ -x ./check ] || ./build.sh
[ -x ../nauty2_8_9/labelg ] || make -C ../nauty2_8_9 labelg > /dev/null
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
canonical() {  # stdin: "graph6 n m b r z"; stdout: "canonical n m b r z", sorted
  # The input is saved first: two readers on one pipe would each get an arbitrary part of it.
  local t
  t=$(mktemp "$out/canonical.XXXXXX")
  cat > "$t"
  awk '{print $1}' "$t" | ../nauty2_8_9/labelg -q > "$t.labels"
  awk '{$1=""; print}' "$t" > "$t.fields"
  paste "$t.labels" "$t.fields" | sort
}
for n in 9 10; do
  pids=()
  for i in 0 1 2 3; do
    ./check -q "$n" "$i/4" > "$out/$n.$i.out" 2> "$out/$n.$i.log" &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
  awk -v n="$n" '$2 == n { print $1, $2, $3, $4, $5, $6 }' residual_near_extremals.txt | canonical > "$out/$n.expected"
  cat "$out/$n".*.out | canonical > "$out/$n.got"
  got=$(wc -l < "$out/$n.got" | tr -d ' ')
  hits=$(cat "$out/$n".*.log | awk '/^hits / { s += $2 } END { print s + 0 }')
  bad=$(awk -v n="$n" '$2 == n && 2 * ($3 - $5) > n * (n - 1) / 2' "$out/$n.got" | wc -l | tr -d ' ')
  if cmp -s "$out/$n.expected" "$out/$n.got" && [ "$got" = "$hits" ] && [ "$bad" = 0 ]; then
    echo "residual census order $n: graphs=$got hits=$hits residual_violations=$bad, same graphs and values as residual_near_extremals.txt up to isomorphism -> OK"
  else
    echo "residual census order $n: graphs=$got hits=$hits residual_violations=$bad -> MISMATCH"
    diff "$out/$n.expected" "$out/$n.got" | head -20 || true
    exit 1
  fi
done
echo "residual census controls OK"
