import Erdos167Split

/-!
# Axiom audit

`lake env lean Audit.lean` prints the axioms used by the public theorems of this repository.
`verify.sh` checks that the output lists only `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Statements of Tuza's conjecture and its split-graph case (type-check only)
example : Prop := Erdos167.erdos_167_stmt
example : Prop := Erdos167.erdos_167_split_stmt

-- The reduction and König's theorem (Erdos167Split/Reduction.lean)
#print axioms Erdos167.SplitTuza.split_graph_tuza_of_dbtl
#print axioms Erdos167.SplitTuza.bipartite_konig_cover_and_matching

-- DBTL without enumeration: triangle-free dense graphs, and at most 6 vertices
#print axioms Erdos167.SplitTuza.four_mul_edges_le_of_cliqueFree_three_not_bipartite
#print axioms Erdos167.SplitTuza.dbtl_of_nu_zero
#print axioms Erdos167.SplitTuza.dbtl_of_card_le_six
#print axioms Erdos167.SplitTuza.erdos_167_split_card_le_six

-- Restatements with the specification vocabulary (Erdos167Split/Statement.lean)
#print axioms Erdos167.SplitTuza.isTrianglePacking_eq_spec
#print axioms Erdos167.SplitTuza.canBeMadeTriangleFree_eq_spec
#print axioms Erdos167.SplitTuza.isSplitGraph_eq_spec
#print axioms Erdos167.SplitTuza.split_graph_tuza_of_dbtl_spec
#print axioms Erdos167.SplitTuza.erdos_167_split_card_le_six_spec

-- Clique part at most 7 and the dense-leaf criterion (Erdos167Split/CardSeven.lean)
#print axioms Erdos167.CardSeven.erdos_167_split_card_le_seven
#print axioms Erdos167.CardSeven.dbtl_of_card_le_seven
#print axioms Erdos167.CardSeven.dbtl_of_card_eq_seven
#print axioms Erdos167.CardSeven.mono_deletion
#print axioms Erdos167.CardSeven.dense_leaf_floor
#print axioms Erdos167.CardSeven.dense_leaf_mono_le_packing
#print axioms Erdos167.CardSeven.dense_leaf_equalities
#print axioms Erdos167.CardSeven.dense_leaf_bound
#print axioms Erdos167.CardSeven.dbtl_of_dense_leaf
#print axioms Erdos167.CardSeven.dense_leaf_top_four
#print axioms Erdos167.CardSeven.cutEqIntegralPrep
#print axioms Erdos167.CardSeven.dbtlEqIntegralPrep
#print axioms Erdos167.CardSeven.dbtlEqFurediPrep
#print axioms Erdos167.CardSeven.dbtlEqRegime3Prep

-- Basic facts about the specification (Erdos167Split/Definitions.lean)
#print axioms Erdos167.erdos_167_split_of_stmt
#print axioms Erdos167.erdos_167_three_mul
#print axioms Erdos167.erdos_167_K4

-- CardEight
#print axioms Erdos167.CardEight.dbtl_of_card_eq_eight_of_two_le
#print axioms Erdos167.CardEight.dbtl_of_card_eq_eight
#print axioms Erdos167.CardEight.dbtl_of_card_le_eight
#print axioms Erdos167.CardEight.erdos_167_split_card_le_eight
#print axioms Erdos167.CardEight.erdos_167_split_card_le_eight_set
#print axioms Erdos167.CardEight.completePacking
#print axioms Erdos167.CardEight.tightGraph
#print axioms Erdos167.CardEight.tightDec
#print axioms Erdos167.CardEight.tightSize
#print axioms Erdos167.CardEight.tightDBTL
#print axioms Erdos167.CardEight.tightPacking
#print axioms Erdos167.CardEight.tightEveryCut

-- CardNine
#print axioms Erdos167.CardNine.dbtl_of_card_eq_nine
#print axioms Erdos167.CardNine.dbtl_of_card_le_nine
#print axioms Erdos167.CardNine.erdos_167_split_card_le_nine
#print axioms Erdos167.CardNine.erdos_167_split_card_le_nine_set
#print axioms Erdos167.CardNine.completePacking
#print axioms Erdos167.CardNine.completeCut
#print axioms Erdos167.CardNine.tightGraph
#print axioms Erdos167.CardNine.tightDec
#print axioms Erdos167.CardNine.tightSize
#print axioms Erdos167.CardNine.tightDBTL
#print axioms Erdos167.CardNine.tightEveryCut
#print axioms Erdos167.CardNine.tightPacking
#print axioms Erdos167.CardNine.tightOptimal
#print axioms Erdos167.CardNine.sparseGraph
#print axioms Erdos167.CardNine.sparseDec
#print axioms Erdos167.CardNine.sparseSize
#print axioms Erdos167.CardNine.sparseCounterexample

-- OpenGap
#print axioms Erdos167.OpenGap.monoEdges
#print axioms Erdos167.OpenGap.inside
#print axioms Erdos167.OpenGap.nbr
#print axioms Erdos167.OpenGap.miss
#print axioms Erdos167.OpenGap.Stable
#print axioms Erdos167.OpenGap.Minimum
#print axioms Erdos167.OpenGap.choices
#print axioms Erdos167.OpenGap.target
#print axioms Erdos167.OpenGap.holes
#print axioms Erdos167.OpenGap.reservation
#print axioms Erdos167.OpenGap.local_hall_reservation
#print axioms Erdos167.OpenGap.dbtl_of_local
#print axioms Erdos167.OpenGap.Phase
#print axioms Erdos167.OpenGap.dbtl_of_global_phase
#print axioms Erdos167.OpenGap.dbtl_of_n_ge_three_tau_bip
#print axioms Erdos167.OpenGap.dbtl_of_n_ge_four_tau_bip
#print axioms Erdos167.OpenGap.packing_after_deletion
#print axioms Erdos167.OpenGap.packing_of_side_sizes
#print axioms Erdos167.OpenGap.Near
#print axioms Erdos167.OpenGap.dbtl_of_near_clique
#print axioms Erdos167.OpenGap.phase_witness
#print axioms Erdos167.OpenGap.near_witness
#print axioms Erdos167.OpenGap.split_graph_tuza_of_global_phase
#print axioms Erdos167.OpenGap.split_graph_tuza_of_n_ge_three_tau_bip
#print axioms Erdos167.OpenGap.split_graph_tuza_of_near_clique

-- C5HomExclusion
#print axioms Erdos167.C5HomExclusion.density_iff
#print axioms Erdos167.C5HomExclusion.cycleFive
#print axioms Erdos167.C5HomExclusion.IsC5Coloring
#print axioms Erdos167.C5HomExclusion.AdmitsC5Hom
#print axioms Erdos167.C5HomExclusion.isC5Coloring_iff_hom
#print axioms Erdos167.C5HomExclusion.isC5Coloring_of_quotient
#print axioms Erdos167.C5HomExclusion.cliqueFree_three_of_isC5Coloring
#print axioms Erdos167.C5HomExclusion.cliqueFree_three_of_c5_hom
#print axioms Erdos167.C5HomExclusion.transversal_of_deleteEdges_isC5Coloring
#print axioms Erdos167.C5HomExclusion.packing_card_le_of_deleteEdges_isC5Coloring
#print axioms Erdos167.C5HomExclusion.unique_packed_triangle_of_cover
#print axioms Erdos167.C5HomExclusion.part
#print axioms Erdos167.C5HomExclusion.partSize
#print axioms Erdos167.C5HomExclusion.alt
#print axioms Erdos167.C5HomExclusion.chord_crossings
#print axioms Erdos167.C5HomExclusion.five_mul_mono_le_card_of_isC5Coloring
#print axioms Erdos167.C5HomExclusion.c5_link_cut_bound
#print axioms Erdos167.C5HomExclusion.c5_hom_strict_dbtl_ge_twelve
#print axioms Erdos167.C5HomExclusion.c5_hom_satisfiesDBTL_ge_twelve
#print axioms Erdos167.C5HomExclusion.c5_hom_no_positive_dbtl_tight_ge_twelve
#print axioms Erdos167.C5HomExclusion.sharpness_eleven

#print axioms Erdos167.CardTen.dbtl_of_card_eq_ten
#print axioms Erdos167.CardTen.dbtl_of_card_le_ten
#print axioms Erdos167.CardTen.erdos_167_split_card_le_ten
#print axioms Erdos167.CardTen.erdos_167_split_card_le_ten_set
#print axioms Erdos167.CardTen.boundaryGraph
#print axioms Erdos167.CardTen.tightGraph
#print axioms Erdos167.CardTen.boundarySize
#print axioms Erdos167.CardTen.tightSize
#print axioms Erdos167.CardTen.boundaryPacking
#print axioms Erdos167.CardTen.boundaryCut
#print axioms Erdos167.CardTen.boundaryCounterexample
#print axioms Erdos167.CardTen.tightPacking
#print axioms Erdos167.CardTen.tightEveryCut
#print axioms Erdos167.CardTen.tightOptimal
#print axioms Erdos167.CardTen.completePacking
#print axioms Erdos167.CardTen.sparseGraph
#print axioms Erdos167.CardTen.sparseDec
#print axioms Erdos167.CardTen.sparseSize
#print axioms Erdos167.CardTen.sparseCounterexample
#print axioms Erdos167.CardTen.tightDBTL
#print axioms Erdos167.OpenGap.dbtl_of_card_eq_twelve_tau_bip_le
#print axioms Erdos167.OpenGap.split_graph_tuza_of_card_eq_twelve_tau_bip_le
#print axioms Erdos167.OpenGap.dbtl_of_seven_n_gt_eighteen_tau_bip
#print axioms Erdos167.OpenGap.split_graph_tuza_of_seven_n_gt_eighteen_tau_bip
#print axioms Erdos167.OpenGap.dbtl_of_n_ge_two_tau_bip_ge_75
#print axioms Erdos167.OpenGap.split_graph_tuza_of_n_ge_two_tau_bip_ge_75
#print axioms Erdos167.OpenGap.dbtl_of_sq_ge_3600_tau_bip
#print axioms Erdos167.OpenGap.split_graph_tuza_of_sq_ge_3600_tau_bip
#print axioms Erdos167.OpenGap.witness_12
#print axioms Erdos167.OpenGap.witness_14
#print axioms Erdos167.OpenGap.witness_76
#print axioms Erdos167.OpenGap.witness_1802

-- Block gluing (Erdos167Split/BlockGluing.lean), new in 1.4.0; preliminary: statements checked separately, wording review may follow
#print axioms Erdos167.BlockGluing.bestCut
#print axioms Erdos167.BlockGluing.cutBound
#print axioms Erdos167.BlockGluing.bestPack
#print axioms Erdos167.BlockGluing.packBound
#print axioms Erdos167.BlockGluing.dbtl_iff
#print axioms Erdos167.BlockGluing.cross_mem
#print axioms Erdos167.BlockGluing.edge_sum
#print axioms Erdos167.BlockGluing.cut_two
#print axioms Erdos167.BlockGluing.pack_two
#print axioms Erdos167.BlockGluing.glue_two
#print axioms Erdos167.BlockGluing.blocks
#print axioms Erdos167.BlockGluing.glue_blocks
#print axioms Erdos167.BlockGluing.six_cut
#print axioms Erdos167.BlockGluing.six_pack
#print axioms Erdos167.BlockGluing.two_cliques_six
#print axioms Erdos167.BlockGluing.two_Ksix_plus_Mfour
#print axioms Erdos167.BlockGluing.reserve
#print axioms Erdos167.BlockGluing.dbtl_iff_mixed
#print axioms Erdos167.BlockGluing.glue_two_from_dbtl
#print axioms Erdos167.BlockGluing.dbtl_of_blocked_case
#print axioms Erdos167.BlockGluing.split_of_blocked_case

-- Six further criteria (Erdos167Split/OpenGapExt2.lean), new in 1.4.0; preliminary: statements checked separately, wording review may follow
#print axioms Erdos167.OpenGap.dbtl_of_n_ge_two_tau_bip_ge_19
#print axioms Erdos167.OpenGap.dbtl_of_card_eq_eleven_tau_bip_le
#print axioms Erdos167.OpenGap.dbtl_of_tau_bip_le_six_margin
#print axioms Erdos167.OpenGap.dbtl_of_card_ge_thirteen_tau_bip_le_six
#print axioms Erdos167.OpenGap.dbtl_of_n_ge_two_tau_bip_margin
#print axioms Erdos167.OpenGap.dbtl_of_sq_ge_400_tau_bip
#print axioms Erdos167.OpenGap.split_graph_tuza_of_n_ge_two_tau_bip_ge_19
#print axioms Erdos167.OpenGap.split_graph_tuza_of_sq_ge_400_tau_bip
#print axioms Erdos167.OpenGap.split_graph_tuza_of_n_ge_two_tau_bip_margin
#print axioms Erdos167.OpenGap.witness_11
#print axioms Erdos167.OpenGap.witness_11_b6
#print axioms Erdos167.OpenGap.witness_12_b6
#print axioms Erdos167.OpenGap.witness_13
#print axioms Erdos167.OpenGap.witness_20
#print axioms Erdos167.OpenGap.witness_202

-- The residual reduction (Erdos167Split/ResidualReduction.lean), new in 1.5.0; preliminary: the statement was read by a separate session, no human review
#print axioms Erdos167.SplitTuza.split_graph_tuza_of_residual
#print axioms Erdos167.SplitTuza.split_graph_tuza_of_residual_spec
#print axioms Erdos167.SplitTuza.transversal_le_two_mul_packing_of_residual
#print axioms Erdos167.SplitTuza.exists_cut_of_satisfiesResidualCut
#print axioms Erdos167.SplitTuza.satisfiesResidualCut_of_exists_cut
#print axioms Erdos167.SplitTuza.satisfiesResidualCut_of_dbtl
#print axioms Erdos167.SplitTuza.split_graph_tuza_of_dbtl_of_residual
#print axioms Erdos167.SplitTuza.satisfiesResidualCut_of_induced
#print axioms Erdos167.SplitTuza.satisfiesResidualCut_of_card_le_six
#print axioms Erdos167.SplitTuza.transversal_le_two_mul_packing_of_card_le_six

-- Include generated declarations and certificate internals in the same axiom check.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in env.header.moduleNames do
    unless (`Erdos167Split).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      for ax in ← Lean.collectAxioms name do
        unless allowed.contains ax do throwError "{name} uses {ax}"
