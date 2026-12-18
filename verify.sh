#!/usr/bin/env bash
# End-to-end verification for this repository, from a clean clone:
#   1. scan of the Lean sources for sorry, admit, native_decide, unsafe, axiom declarations and set_option,
#   2. lake build (fails on any error or warning),
#   3. axiom audit of the public theorems (only propext, Classical.choice, Quot.sound allowed),
#   4. nauty 2.8.9 download (SHA-256 checked) and build of the three DBTL checkers,
#   5. planted-violation tests, recorded-file checksums and the equality-witness verifiers,
#   6. the three checkers on every order k <= 9, compared with checkers/expected_counts.tsv,
#   7. presence of the note.
# Ends with the single line VERIFY_OK, or exits non-zero with VERIFY_FAILED.
# Orders 10 and 11 are separate commands (see README.md, "How to verify").
set -euo pipefail

cd "$(dirname "$0")"

fail() { echo "verify.sh: $*" >&2; echo "VERIFY_FAILED"; exit 1; }
trap 'echo "VERIFY_FAILED"' ERR

command -v lake >/dev/null 2>&1 || fail "lake not found (install elan: https://lean-lang.org/install/)"
PY=""
for c in python3 python3.14 python3.13 python3.12 python3.11 python3.10; do
  if command -v "$c" >/dev/null 2>&1 && "$c" -c 'import sys; sys.exit(sys.version_info < (3, 10))'; then
    PY="$(command -v "$c")"; break
  fi
done
[ -n "$PY" ] || fail "Python 3.10 or later not found"
command -v python3 >/dev/null 2>&1 || fail "python3 not found"
command -v cc >/dev/null 2>&1 || fail "no C compiler found (cc)"
command -v c++ >/dev/null 2>&1 || fail "no C++ compiler found (c++)"
command -v curl >/dev/null 2>&1 || [ -n "${NAUTY_TARBALL:-}" ] || fail "curl not found (or set NAUTY_TARBALL)"
export PYTHONDONTWRITEBYTECODE=1
START=$(date +%s)

LEAN_FILES="Erdos167Split.lean Erdos167Split/*.lean Erdos167Split/CardNine/*.lean Erdos167Split/CardTen/*.lean Audit.lean"
# The modules added in 1.4.0 and 1.5.0 must be present, so that the scan below covers them.
for f in Erdos167Split/BlockGluing.lean Erdos167Split/OpenGapExt2.lean Erdos167Split/ResidualReduction.lean; do
  [ -s "$f" ] || fail "$f is missing"
done

echo "== 1. Source scan =="
"$PY" -I - $LEAN_FILES <<'PYEOF'
import re, sys
bad = []
patterns = {
    "sorry": r"\bsorry\b",
    "admit": r"\badmit\b",
    "native_decide": r"\bnative_decide\b",
    "unsafe": r"\bunsafe\b",
    "axiom declaration": r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?axiom\s",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"@\[\s*extern\b",
    "debug.skipKernelTC": r"skipKernelTC",
    "set_option": r"\bset_option\b",
    "opaque": r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*opaque\s",
    "ofReduceBool": r"ofReduceBool",
}
for path in sys.argv[1:]:
    text = open(path, encoding="utf-8").read()
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)   # block and doc comments
    code = re.sub(r"--[^\n]*", "", code)              # line comments
    for name, pat in patterns.items():
        for m in re.finditer(pat, code, re.M):
            bad.append(f"{path}: {name}")
if bad:
    print("\n".join(sorted(set(bad))))
    sys.exit(1)
print(f"source scan OK ({len(sys.argv) - 1} files; no sorry, admit, native_decide, unsafe, axiom, set_option)")
PYEOF

echo "== 2. lake build =="
if [ ! -d .lake/packages/mathlib ]; then
  echo "Mathlib not present: fetching the prebuilt Mathlib cache (lake exe cache get)"
  lake exe cache get
fi
BUILD_LOG="$(mktemp)"
lake build 2>&1 | tee "$BUILD_LOG"
if grep -Eq "(^|[^A-Za-z])(error|warning):" "$BUILD_LOG"; then
  rm -f "$BUILD_LOG"; fail "lake build reported errors or warnings"
fi
rm -f "$BUILD_LOG"

echo "== 3. Axiom audit (lake env lean Audit.lean) =="
AUDIT_LOG="$(mktemp)"
lake env lean Audit.lean > "$AUDIT_LOG" 2>&1 || { cat "$AUDIT_LOG"; rm -f "$AUDIT_LOG"; fail "Audit.lean failed"; }
cat "$AUDIT_LOG"
"$PY" -I - "$AUDIT_LOG" <<'PYEOF'
import re, sys
out = open(sys.argv[1], encoding="utf-8").read()
if re.search(r":\d+:\d+: (error|warning)", out):
    sys.exit("audit: errors or warnings in Audit.lean")
allowed = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
for name, ax in rows:
    extra = {a.strip() for a in ax.split(",") if a.strip()} - allowed
    if extra:
        sys.exit(f"audit: {name} uses {sorted(extra)}")
required = {
    "Erdos167.CardTen.dbtl_of_card_eq_ten",
    "Erdos167.CardTen.dbtl_of_card_le_ten",
    "Erdos167.CardTen.erdos_167_split_card_le_ten",
    "Erdos167.CardTen.erdos_167_split_card_le_ten_set",
    "Erdos167.CardTen.boundaryGraph",
    "Erdos167.CardTen.tightGraph",
    "Erdos167.CardTen.boundarySize",
    "Erdos167.CardTen.tightSize",
    "Erdos167.CardTen.boundaryPacking",
    "Erdos167.CardTen.boundaryCut",
    "Erdos167.CardTen.boundaryCounterexample",
    "Erdos167.CardTen.tightPacking",
    "Erdos167.CardTen.tightEveryCut",
    "Erdos167.CardTen.tightOptimal",
    "Erdos167.CardTen.completePacking",
    "Erdos167.CardTen.sparseGraph",
    "Erdos167.CardTen.sparseDec",
    "Erdos167.CardTen.sparseSize",
    "Erdos167.CardTen.sparseCounterexample",
    "Erdos167.CardTen.tightDBTL",
    "Erdos167.OpenGap.dbtl_of_card_eq_twelve_tau_bip_le",
    "Erdos167.OpenGap.split_graph_tuza_of_card_eq_twelve_tau_bip_le",
    "Erdos167.OpenGap.dbtl_of_seven_n_gt_eighteen_tau_bip",
    "Erdos167.OpenGap.split_graph_tuza_of_seven_n_gt_eighteen_tau_bip",
    "Erdos167.OpenGap.dbtl_of_n_ge_two_tau_bip_ge_75",
    "Erdos167.OpenGap.split_graph_tuza_of_n_ge_two_tau_bip_ge_75",
    "Erdos167.OpenGap.dbtl_of_sq_ge_3600_tau_bip",
    "Erdos167.OpenGap.split_graph_tuza_of_sq_ge_3600_tau_bip",
    "Erdos167.OpenGap.witness_12",
    "Erdos167.OpenGap.witness_14",
    "Erdos167.OpenGap.witness_76",
    "Erdos167.OpenGap.witness_1802",
    "Erdos167.SplitTuza.split_graph_tuza_of_dbtl",
    "Erdos167.SplitTuza.split_graph_tuza_of_dbtl_spec",
    "Erdos167.SplitTuza.bipartite_konig_cover_and_matching",
    "Erdos167.SplitTuza.dbtl_of_nu_zero",
    "Erdos167.SplitTuza.dbtl_of_card_le_six",
    "Erdos167.SplitTuza.erdos_167_split_card_le_six",
    "Erdos167.SplitTuza.erdos_167_split_card_le_six_spec",
    "Erdos167.SplitTuza.isTrianglePacking_eq_spec",
    "Erdos167.SplitTuza.canBeMadeTriangleFree_eq_spec",
    "Erdos167.SplitTuza.isSplitGraph_eq_spec",
    "Erdos167.CardSeven.erdos_167_split_card_le_seven",
    "Erdos167.CardSeven.dbtl_of_card_le_seven",
    "Erdos167.CardSeven.dbtl_of_card_eq_seven",
    "Erdos167.CardSeven.mono_deletion",
    "Erdos167.CardSeven.dense_leaf_floor",
    "Erdos167.CardSeven.dense_leaf_mono_le_packing",
    "Erdos167.CardSeven.dense_leaf_equalities",
    "Erdos167.CardSeven.dense_leaf_bound",
    "Erdos167.CardSeven.dbtl_of_dense_leaf",
    "Erdos167.CardSeven.dense_leaf_top_four",
    "Erdos167.CardSeven.cutEqIntegralPrep",
    "Erdos167.CardSeven.dbtlEqIntegralPrep",
    "Erdos167.CardSeven.dbtlEqFurediPrep",
    "Erdos167.CardSeven.dbtlEqRegime3Prep",
    "Erdos167.OpenGap.monoEdges",
    "Erdos167.OpenGap.inside",
    "Erdos167.OpenGap.nbr",
    "Erdos167.OpenGap.miss",
    "Erdos167.OpenGap.Stable",
    "Erdos167.OpenGap.Minimum",
    "Erdos167.OpenGap.choices",
    "Erdos167.OpenGap.target",
    "Erdos167.OpenGap.holes",
    "Erdos167.OpenGap.reservation",
    "Erdos167.OpenGap.local_hall_reservation",
    "Erdos167.OpenGap.dbtl_of_local",
    "Erdos167.OpenGap.Phase",
    "Erdos167.OpenGap.dbtl_of_global_phase",
    "Erdos167.OpenGap.dbtl_of_n_ge_three_tau_bip",
    "Erdos167.OpenGap.dbtl_of_n_ge_four_tau_bip",
    "Erdos167.OpenGap.packing_after_deletion",
    "Erdos167.OpenGap.packing_of_side_sizes",
    "Erdos167.OpenGap.Near",
    "Erdos167.OpenGap.dbtl_of_near_clique",
    "Erdos167.OpenGap.phase_witness",
    "Erdos167.OpenGap.near_witness",
    "Erdos167.OpenGap.split_graph_tuza_of_global_phase",
    "Erdos167.OpenGap.split_graph_tuza_of_n_ge_three_tau_bip",
    "Erdos167.OpenGap.split_graph_tuza_of_near_clique",
    "Erdos167.C5HomExclusion.density_iff",
    "Erdos167.C5HomExclusion.cycleFive",
    "Erdos167.C5HomExclusion.IsC5Coloring",
    "Erdos167.C5HomExclusion.AdmitsC5Hom",
    "Erdos167.C5HomExclusion.isC5Coloring_iff_hom",
    "Erdos167.C5HomExclusion.isC5Coloring_of_quotient",
    "Erdos167.C5HomExclusion.cliqueFree_three_of_isC5Coloring",
    "Erdos167.C5HomExclusion.cliqueFree_three_of_c5_hom",
    "Erdos167.C5HomExclusion.transversal_of_deleteEdges_isC5Coloring",
    "Erdos167.C5HomExclusion.packing_card_le_of_deleteEdges_isC5Coloring",
    "Erdos167.C5HomExclusion.unique_packed_triangle_of_cover",
    "Erdos167.C5HomExclusion.part",
    "Erdos167.C5HomExclusion.partSize",
    "Erdos167.C5HomExclusion.alt",
    "Erdos167.C5HomExclusion.chord_crossings",
    "Erdos167.C5HomExclusion.five_mul_mono_le_card_of_isC5Coloring",
    "Erdos167.C5HomExclusion.c5_link_cut_bound",
    "Erdos167.C5HomExclusion.c5_hom_strict_dbtl_ge_twelve",
    "Erdos167.C5HomExclusion.c5_hom_satisfiesDBTL_ge_twelve",
    "Erdos167.C5HomExclusion.c5_hom_no_positive_dbtl_tight_ge_twelve",
    "Erdos167.C5HomExclusion.sharpness_eleven",
    "Erdos167.CardEight.dbtl_of_card_eq_eight_of_two_le",
    "Erdos167.CardEight.dbtl_of_card_eq_eight",
    "Erdos167.CardEight.dbtl_of_card_le_eight",
    "Erdos167.CardEight.erdos_167_split_card_le_eight",
    "Erdos167.CardEight.erdos_167_split_card_le_eight_set",
    "Erdos167.CardEight.completePacking",
    "Erdos167.CardEight.tightGraph",
    "Erdos167.CardEight.tightDec",
    "Erdos167.CardEight.tightSize",
    "Erdos167.CardEight.tightDBTL",
    "Erdos167.CardEight.tightPacking",
    "Erdos167.CardEight.tightEveryCut",
    "Erdos167.CardNine.dbtl_of_card_eq_nine",
    "Erdos167.CardNine.dbtl_of_card_le_nine",
    "Erdos167.CardNine.erdos_167_split_card_le_nine",
    "Erdos167.CardNine.erdos_167_split_card_le_nine_set",
    "Erdos167.CardNine.completePacking",
    "Erdos167.CardNine.completeCut",
    "Erdos167.CardNine.tightGraph",
    "Erdos167.CardNine.tightDec",
    "Erdos167.CardNine.tightSize",
    "Erdos167.CardNine.tightDBTL",
    "Erdos167.CardNine.tightEveryCut",
    "Erdos167.CardNine.tightPacking",
    "Erdos167.CardNine.tightOptimal",
    "Erdos167.CardNine.sparseGraph",
    "Erdos167.CardNine.sparseDec",
    "Erdos167.CardNine.sparseSize",
    "Erdos167.CardNine.sparseCounterexample",
    # 1.4.0: block gluing
    "Erdos167.BlockGluing.bestCut",
    "Erdos167.BlockGluing.cutBound",
    "Erdos167.BlockGluing.bestPack",
    "Erdos167.BlockGluing.packBound",
    "Erdos167.BlockGluing.dbtl_iff",
    "Erdos167.BlockGluing.cross_mem",
    "Erdos167.BlockGluing.edge_sum",
    "Erdos167.BlockGluing.cut_two",
    "Erdos167.BlockGluing.pack_two",
    "Erdos167.BlockGluing.glue_two",
    "Erdos167.BlockGluing.blocks",
    "Erdos167.BlockGluing.glue_blocks",
    "Erdos167.BlockGluing.six_cut",
    "Erdos167.BlockGluing.six_pack",
    "Erdos167.BlockGluing.two_cliques_six",
    "Erdos167.BlockGluing.two_Ksix_plus_Mfour",
    "Erdos167.BlockGluing.reserve",
    "Erdos167.BlockGluing.dbtl_iff_mixed",
    "Erdos167.BlockGluing.glue_two_from_dbtl",
    "Erdos167.BlockGluing.dbtl_of_blocked_case",
    "Erdos167.BlockGluing.split_of_blocked_case",
    # 1.4.0: six further criteria
    "Erdos167.OpenGap.dbtl_of_n_ge_two_tau_bip_ge_19",
    "Erdos167.OpenGap.dbtl_of_card_eq_eleven_tau_bip_le",
    "Erdos167.OpenGap.dbtl_of_tau_bip_le_six_margin",
    "Erdos167.OpenGap.dbtl_of_card_ge_thirteen_tau_bip_le_six",
    "Erdos167.OpenGap.dbtl_of_n_ge_two_tau_bip_margin",
    "Erdos167.OpenGap.dbtl_of_sq_ge_400_tau_bip",
    "Erdos167.OpenGap.split_graph_tuza_of_n_ge_two_tau_bip_ge_19",
    "Erdos167.OpenGap.split_graph_tuza_of_sq_ge_400_tau_bip",
    "Erdos167.OpenGap.split_graph_tuza_of_n_ge_two_tau_bip_margin",
    "Erdos167.OpenGap.witness_11",
    "Erdos167.OpenGap.witness_11_b6",
    "Erdos167.OpenGap.witness_12_b6",
    "Erdos167.OpenGap.witness_13",
    "Erdos167.OpenGap.witness_20",
    "Erdos167.OpenGap.witness_202",
    # 1.5.0: residual reduction
    "Erdos167.SplitTuza.split_graph_tuza_of_residual",
    "Erdos167.SplitTuza.split_graph_tuza_of_residual_spec",
    "Erdos167.SplitTuza.transversal_le_two_mul_packing_of_residual",
    "Erdos167.SplitTuza.exists_cut_of_satisfiesResidualCut",
    "Erdos167.SplitTuza.satisfiesResidualCut_of_exists_cut",
    "Erdos167.SplitTuza.satisfiesResidualCut_of_dbtl",
    "Erdos167.SplitTuza.split_graph_tuza_of_dbtl_of_residual",
    "Erdos167.SplitTuza.satisfiesResidualCut_of_induced",
    "Erdos167.SplitTuza.satisfiesResidualCut_of_card_le_six",
    "Erdos167.SplitTuza.transversal_le_two_mul_packing_of_card_le_six",
}
missing = sorted(required - {n for n, _ in rows})
if missing:
    sys.exit(f"audit: missing required declarations {missing}")
print(f"audit OK ({len(rows)} declarations, axioms within {sorted(allowed)})")
PYEOF
rm -f "$AUDIT_LOG"

echo "== 4. nauty 2.8.9 and the three DBTL checkers =="
checkers/fetch_nauty.sh || fail "could not fetch or build nauty 2.8.9"
checkers/graph6_checker/build.sh || fail "graph6 checker did not build"
checkers/geng_callback_checker/build.sh || fail "callback checker did not build"
checkers/census_checker/build.sh || fail "census checker did not build"

echo "== 5. Planted-violation tests =="
checkers/graph6_checker/controls.sh || fail "graph6 checker controls"
checkers/geng_callback_checker/controls.sh || fail "callback checker controls"
"$PY" -I checkers/geng_callback_checker/verify_tight.py checkers/geng_callback_checker/results/order11_witnesses.txt \
  || fail "order-11 equality witnesses"
echo "order-11 equality witnesses: cut and packing optima recomputed in Python for the 5 recorded graphs"
( cd checkers/census_checker && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi ) \
  || fail "census checker files do not match SHA256SUMS"
"$PY" -I checkers/census_checker/verify_certificates.py || fail "equality witnesses of the census checker"

echo "== 6. The three checkers on k <= 9 =="
for k in 1 2 3 4 5 6 7 8 9; do
  checkers/graph6_checker/run_order.sh "$k" | tail -1 || fail "graph6 checker, k=$k"
  checkers/geng_callback_checker/run_order.sh "$k" | tail -1 || fail "callback checker, k=$k"
  if [ "$k" -ge 3 ]; then
    checkers/census_checker/run_order.sh "$k" | tail -1 || fail "census checker, k=$k"
  fi
done

echo "== 7. Note present =="
[ -s paper/split_tuza_note.tex ] && [ -s paper/split_tuza_note.pdf ] || fail "paper/split_tuza_note.tex or .pdf missing"
echo "note OK"

echo "total wall time $(( $(date +%s) - START ))s"
trap - ERR
echo "VERIFY_OK"
