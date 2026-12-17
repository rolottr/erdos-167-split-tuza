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
