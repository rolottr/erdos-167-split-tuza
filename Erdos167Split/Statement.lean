import Erdos167Split.Definitions
import Erdos167Split.Reduction

/-!
# The reduction stated with the specification vocabulary

`Erdos167Split/Reduction.lean` uses its own copies of the packing, deletion and split-graph
predicates. This file checks that each copy is definitionally equal to the corresponding
definition in `Erdos167Split/Definitions.lean` (the vocabulary of the Tuza's conjecture statement
`Erdos167.erdos_167_stmt`), and restates the two main theorems with that vocabulary.
-/

namespace Erdos167
namespace SplitTuza

/-- The packing predicate of the reduction file is the specification's `IsTrianglePacking`. -/
theorem isTrianglePacking_eq_spec {V : Type*} [DecidableEq V] :
    (IsTrianglePacking : SimpleGraph V → Finset (Finset V) → Prop) =
      _root_.SimpleGraph.IsTrianglePacking := rfl

/-- The deletion predicate of the reduction file is the specification's `CanBeMadeTriangleFree`. -/
theorem canBeMadeTriangleFree_eq_spec {V : Type*} :
    (CanBeMadeTriangleFree : SimpleGraph V → ℕ → Prop) =
      _root_.SimpleGraph.CanBeMadeTriangleFree := rfl

/-- The split-graph predicate of the reduction file is the specification's `IsSplitGraph`. -/
theorem isSplitGraph_eq_spec {V : Type*} :
    (IsSplitGraph : SimpleGraph V → Prop) = _root_.Erdos167.IsSplitGraph := rfl

/-- `split_graph_tuza_of_dbtl` with the specification's `IsTrianglePacking` and
`CanBeMadeTriangleFree`. -/
theorem split_graph_tuza_of_dbtl_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (hK_clique : G.IsClique (K : Set V))
    (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (hDBTL : ∀ (H : SimpleGraph ↥K) [DecidableRel H.Adj],
      K.card.choose 2 < 2 * H.edgeFinset.card → SatisfiesDBTL H)
    (k : ℕ) (hk : ∀ T, _root_.SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    _root_.SimpleGraph.CanBeMadeTriangleFree G (2 * k) :=
  split_graph_tuza_of_dbtl G K hK_clique hI_indep hDBTL k hk

/-- `erdos_167_split_card_le_six` with the specification's `IsTrianglePacking` and
`CanBeMadeTriangleFree`. -/
theorem erdos_167_split_card_le_six_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) (hK_card : K.card ≤ 6)
    (hK_clique : G.IsClique (K : Set V))
    (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (k : ℕ) (hk : ∀ T, _root_.SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    _root_.SimpleGraph.CanBeMadeTriangleFree G (2 * k) :=
  erdos_167_split_card_le_six G K hK_card hK_clique hI_indep k hk

end SplitTuza
end Erdos167
