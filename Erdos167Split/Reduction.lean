import Mathlib

/-!
# Split-graph Tuza from the dense bipartite-Tuza lemma (DBTL)

This file proves, in Lean 4 with Mathlib and only the axioms `propext`, `Classical.choice` and
`Quot.sound`:

1. `bipartite_konig_cover_and_matching`: König's theorem for bipartite graphs, via Hall's
   marriage theorem (a vertex cover and a matching of the same size).
2. `split_graph_tuza_of_dbtl`: let `G` be a finite graph whose vertex set splits into a clique `K`
   and an independent set `Kᶜ`. If every graph `H` on the vertex set `K` with
   `2 * |E(H)| > C(|K|, 2)` satisfies `SatisfiesDBTL H`, then for every `k`, if every
   edge-disjoint triangle packing of `G` has at most `k` triangles, `G` can be made
   triangle-free by deleting at most `2 * k` edges.
3. `four_mul_edges_le_of_cliqueFree_three_not_bipartite` and `dbtl_of_nu_zero`: a triangle-free
   graph on `n` vertices that is not bipartite has `4 * |E| ≤ (n - 1)^2 + 4`, so a triangle-free
   graph with more than half of all pairs as edges is bipartite.
4. `dbtl_of_card_le_six`: DBTL for every graph on at most 6 vertices, proved without enumeration.
5. `erdos_167_split_card_le_six`: Tuza's conjecture for every finite split graph with `|K| ≤ 6`.

`SatisfiesDBTL H` says: there are a vertex set `A` and an edge-disjoint triangle packing `P` of `H`
such that at most `2 * |P|` edges of `H` have both ends on the same side of `(A, Aᶜ)`.

The definitions `IsTrianglePacking`, `CanBeMadeTriangleFree` and `IsSplitGraph` below have the same
bodies as `SimpleGraph.IsTrianglePacking`, `SimpleGraph.CanBeMadeTriangleFree` and
`Erdos167.IsSplitGraph` in `Erdos167Split/Definitions.lean`. `Erdos167Split/Statement.lean` restates
the reduction with those definitions and closes it from this file.

Provenance: this file is `experiments/shared_specs/Erdos167DBTLPrep.lean` of the development
repository with the namespace renamed from `Erdos167.DBTLPrep` to `Erdos167.SplitTuza` and some
documentation comments rewritten. No proof was changed.
-/

namespace Erdos167
namespace SplitTuza

open SimpleGraph

/-! ### Part 0: Specification Mirrors (`rfl`-identical to `Erdos167Def.lean`) -/

/-- Edge-disjoint triangle packing (`rfl`-identical to `SimpleGraph.IsTrianglePacking`). -/
def IsTrianglePacking {V : Type*} [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).Pairwise (fun s t ↦ (s ∩ t).card ≤ 1)

/-- `G` can be made triangle-free by deleting at most `m` edges
(`rfl`-identical to `SimpleGraph.CanBeMadeTriangleFree`). -/
def CanBeMadeTriangleFree {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card ≤ m ∧
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- Split-graph predicate (`rfl`-identical to `Erdos167.IsSplitGraph`). -/
def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ

open Classical in
/-- Edges of `H` crossing the bipartition `(A, Aᶜ)`. -/
noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter (fun e ↦ ∃ u v, e = s(u, v) ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)))

private theorem mem_cutEdges_mk_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) {u v : V} :
    s(u, v) ∈ cutEdges H A ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)) := by
  classical
  simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨hadj, x, y, heq, hcut⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, hcut⟩
    · exact ⟨hadj, hcut.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  · rintro ⟨hadj, hcut⟩
    exact ⟨hadj, u, v, rfl, hcut⟩

/-- Dense Bipartite-Tuza Lemma (`DBTL`) predicate on a finite graph `H`:
`H` has a bipartition `A` and an edge-disjoint triangle packing `P` with
`τ_bip(H) ≤ |E(H) \ cutEdges H A| ≤ 2 * |P|`. -/
def SatisfiesDBTL {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∃ A : Finset V, ∃ P : Finset (Finset V),
    IsTrianglePacking H P ∧ (H.edgeFinset \ cutEdges H A).card ≤ 2 * P.card

/-- Non-cut (monochromatic) edges of `H` under bipartition `(A, Aᶜ)`. -/
private theorem mem_monoEdges_mk_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) {u v : V} :
    s(u, v) ∈ H.edgeFinset \ cutEdges H A ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∉ A ∧ v ∉ A)) := by
  rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_cutEdges_mk_iff]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨hadj, ?_⟩
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact Or.inl ⟨hu, hv⟩
    · exact (hnot ⟨hadj, Or.inl ⟨hu, hv⟩⟩).elim
    · exact (hnot ⟨hadj, Or.inr ⟨hu, hv⟩⟩).elim
    · exact Or.inr ⟨hu, hv⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · refine ⟨hadj, fun ⟨_, h⟩ ↦ ?_⟩; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> contradiction
    · refine ⟨hadj, fun ⟨_, h⟩ ↦ ?_⟩; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> contradiction

/-! ### Part 1: Unweighted Bipartite König Theorem via Hall's Marriage Theorem -/

/-- A pairwise vertex-disjoint matching of edges in a simple graph `H`. -/
def IsMatching {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ H.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)

/-- Bipartite König Theorem via Hall's Marriage Theorem: for disjoint `L, R : Finset V` and
bipartite adjacency `adj`, there exists a vertex cover `(U_L, U_R)` AND a matching of edges
`M ⊆ {s(u, v) | u ∈ L, v ∈ R, adj u v}` with `|U_L| + |U_R| = |M|`. -/
theorem bipartite_konig_cover_and_matching {V : Type*} [DecidableEq V]
    (L R : Finset V) (hdisj : Disjoint L R) (adj : V → V → Prop) [DecidableRel adj] :
    ∃ U_L U_R : Finset V, ∃ M : Finset (Sym2 V),
      U_L ⊆ L ∧ U_R ⊆ R ∧
      (∀ u ∈ L, ∀ v ∈ R, adj u v → u ∈ U_L ∨ v ∈ U_R) ∧
      (∀ e ∈ M, ∃ u ∈ L, ∃ v ∈ R, adj u v ∧ e = s(u, v)) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) ∧
      U_L.card + U_R.card = M.card := by
  classical
  let N : V → Finset V := fun u ↦ R.filter (fun v ↦ adj u v)
  let score : Finset V → ℤ := fun S ↦ (S.card : ℤ) - ((S.biUnion N).card : ℤ)
  have hpow_ne : L.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset L⟩
  obtain ⟨S, hS_pow, hS_max⟩ := Finset.exists_max_image L.powerset score hpow_ne
  have hS_sub : S ⊆ L := Finset.mem_powerset.mp hS_pow
  let U_L : Finset V := L \ S
  let U_R : Finset V := S.biUnion N
  have hUR_sub : U_R ⊆ R := fun v hv ↦ by
    obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hvu).1
  have hcover : ∀ u ∈ L, ∀ v ∈ R, adj u v → u ∈ U_L ∨ v ∈ U_R := by
    intro u huL v hvR huv
    by_cases huS : u ∈ S
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨hvR, huv⟩⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨huL, huS⟩)
  -- Hall #1: match U_L injectively into R \ U_R
  let t₁ : ↥U_L → Finset V := fun u ↦ N u.1 \ U_R
  have hHall1 : ∀ A : Finset ↥U_L, A.card ≤ (A.biUnion t₁).card := by
    intro A
    let A' : Finset V := A.image Subtype.val
    have hA'_card : A'.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hA'_sub_UL : A' ⊆ U_L := fun u hu ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu; exact a.2
    have hdisj_SA : Disjoint S A' := Finset.disjoint_left.mpr fun u huS huA' ↦
      (Finset.mem_sdiff.mp (hA'_sub_UL huA')).2 huS
    have hSA_pow : S ∪ A' ∈ L.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset hS_sub (hA'_sub_UL.trans Finset.sdiff_subset))
    have hmax1 := hS_max (S ∪ A') hSA_pow
    have hbiU : (S ∪ A').biUnion N = U_R ∪ A.biUnion t₁ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, U_R, t₁, A',
        Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨u, huS | ⟨a, haUL, haA, rfl⟩, hvNu⟩
        · exact Or.inl ⟨u, huS, hvNu⟩
        · by_cases hvUR : ∃ x ∈ S, v ∈ N x
          · exact Or.inl hvUR
          · exact Or.inr ⟨a, haUL, haA, hvNu, hvUR⟩
      · rintro (⟨u, huS, hvNu⟩ | ⟨a, haUL, haA, hvNa, _⟩)
        · exact ⟨u, Or.inl huS, hvNu⟩
        · exact ⟨a, Or.inr ⟨a, haUL, haA, rfl⟩, hvNa⟩
    have hdisj_UR : Disjoint U_R (A.biUnion t₁) := Finset.disjoint_left.mpr fun v hvUR hvA ↦ by
      obtain ⟨a, _, hva⟩ := Finset.mem_biUnion.mp hvA
      exact (Finset.mem_sdiff.mp hva).2 hvUR
    dsimp only [score] at hmax1
    rw [Finset.card_union_of_disjoint hdisj_SA, hA'_card, hbiU,
      Finset.card_union_of_disjoint hdisj_UR] at hmax1
    dsimp only [U_R] at hmax1
    omega
  obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t₁).mp hHall1
  -- Hall #2: match U_R injectively into S
  let t₂ : ↥U_R → Finset V := fun v ↦ S.filter (fun u ↦ adj u v.1)
  have hHall2 : ∀ B : Finset ↥U_R, B.card ≤ (B.biUnion t₂).card := by
    intro B
    let B' : Finset V := B.image Subtype.val
    have hB'_card : B'.card = B.card := Finset.card_image_of_injective B Subtype.val_injective
    have hB'_sub_UR : B' ⊆ U_R := fun v hv ↦ by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv; exact b.2
    let M0 : Finset V := B.biUnion t₂
    have hM0_sub_S : M0 ⊆ S := fun u hu ↦ by
      obtain ⟨b, _, hub⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp hub).1
    let S' : Finset V := S \ M0
    have hS'_pow : S' ∈ L.powerset :=
      Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hS_sub)
    have hmax2 := hS_max S' hS'_pow
    have hS'N_sub : S'.biUnion N ⊆ U_R \ B' := by
      intro v hv
      obtain ⟨u, huS', hvNu⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_sdiff.mp huS' with ⟨huS, huNotM⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huS, hvNu⟩, fun hvB' ↦ ?_⟩
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hvB'
      apply huNotM
      exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨huS, (Finset.mem_filter.mp hvNu).2⟩⟩
    have hcard_S'N : (S'.biUnion N).card ≤ U_R.card - B.card := by
      calc (S'.biUnion N).card ≤ (U_R \ B').card := Finset.card_le_card hS'N_sub
        _ = U_R.card - B'.card := Finset.card_sdiff_of_subset hB'_sub_UR
        _ = U_R.card - B.card := by rw [hB'_card]
    have hcard_S' : S'.card = S.card - M0.card := Finset.card_sdiff_of_subset hM0_sub_S
    have hM0_le_S : M0.card ≤ S.card := Finset.card_le_card hM0_sub_S
    have hB_le_UR : B.card ≤ U_R.card := hB'_card ▸ Finset.card_le_card hB'_sub_UR
    dsimp only [score] at hmax2
    dsimp only [U_R, M0] at hmax2 hcard_S'N hcard_S' hM0_le_S hB_le_UR
    omega
  obtain ⟨f₂, hf₂_inj, hf₂_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t₂).mp hHall2
  -- Combine both disjoint matchings M₁ = {s(u, f₁ u) | u ∈ U_L} and M₂ = {s(f₂ v, v) | v ∈ U_R}
  let M₁ : Finset (Sym2 V) := (Finset.univ : Finset ↥U_L).image (fun u ↦ s(u.1, f₁ u))
  let M₂ : Finset (Sym2 V) := (Finset.univ : Finset ↥U_R).image (fun v ↦ s(f₂ v, v.1))
  have hM₁_card : M₁.card = U_L.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro u₁ u₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Subtype.ext h
      · have hu1L : u₁.1 ∈ L := (Finset.mem_sdiff.mp u₁.2).1
        have hf2R : f₁ u₂ ∈ R := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hf₁_mem u₂)).1).1
        exact (Finset.disjoint_left.mp hdisj hu1L (h ▸ hf2R)).elim
  have hM₂_card : M₂.card = U_R.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro v₁ v₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact Subtype.ext h
      · have hv1R : v₁.1 ∈ R := hUR_sub v₁.2
        have hf2L : f₂ v₂ ∈ L := hS_sub (Finset.mem_filter.mp (hf₂_mem v₂)).1
        exact (Finset.disjoint_left.mp hdisj hf2L (h ▸ hv1R)).elim
  have hM₁₂_disj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v, _, heq⟩ := Finset.mem_image.mp h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨huS_eq, _⟩ | ⟨_, huv_eq⟩
    · have hf2S : f₂ v ∈ S := (Finset.mem_filter.mp (hf₂_mem v)).1
      exact (Finset.mem_sdiff.mp u.2).2 (huS_eq ▸ hf2S)
    · have huL : u.1 ∈ L := (Finset.mem_sdiff.mp u.2).1
      exact Finset.disjoint_left.mp hdisj huL (huv_eq ▸ hUR_sub v.2)
  refine ⟨U_L, U_R, M₁ ∪ M₂, Finset.sdiff_subset, hUR_sub, hcover, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
      have hf := Finset.mem_filter.mp (Finset.mem_sdiff.mp (hf₁_mem u)).1
      exact ⟨u.1, (Finset.mem_sdiff.mp u.2).1, f₁ u, hf.1, hf.2, rfl⟩
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
      have hf := Finset.mem_filter.mp (hf₂_mem v)
      exact ⟨f₂ v, hS_sub hf.1, v.1, hUR_sub v.2, hf.2, rfl⟩
  · -- Vertex-disjointness of M₁ ∪ M₂
    intro e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩
    rcases Finset.mem_union.mp h1 with h1a | h1b <;> rcases Finset.mem_union.mp h2 with h2a | h2b
    · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1a
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h2a
      rw [Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hne (by rw [Subtype.ext h])
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp u₁.2).1
          (h ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hf₁_mem u₂)).1).1)
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp u₂.2).1
          (h.symm ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hf₁_mem u₁)).1).1)
      · exact hne (by rw [hf₁_inj h])
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1a
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2b
      rw [Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact (Finset.mem_sdiff.mp u.2).2 (h ▸ (Finset.mem_filter.mp (hf₂_mem v)).1)
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp u.2).1 (h ▸ hUR_sub v.2)
      · exact Finset.disjoint_left.mp hdisj (hS_sub (Finset.mem_filter.mp (hf₂_mem v)).1)
          (h.symm ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hf₁_mem u)).1).1)
      · exact (Finset.mem_sdiff.mp (hf₁_mem u)).2 (h ▸ v.2)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1b
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2a
      rw [Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact (Finset.mem_sdiff.mp u.2).2 (h.symm ▸ (Finset.mem_filter.mp (hf₂_mem v)).1)
      · exact Finset.disjoint_left.mp hdisj (hS_sub (Finset.mem_filter.mp (hf₂_mem v)).1)
          (h ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hf₁_mem u)).1).1)
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp u.2).1 (h.symm ▸ hUR_sub v.2)
      · exact (Finset.mem_sdiff.mp (hf₁_mem u)).2 (h.symm ▸ v.2)
    · obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1b
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp h2b
      rw [Sym2.mem_iff] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hne (by rw [hf₂_inj h])
      · exact Finset.disjoint_left.mp hdisj (hS_sub (Finset.mem_filter.mp (hf₂_mem v₁)).1)
          (h ▸ hUR_sub v₂.2)
      · exact Finset.disjoint_left.mp hdisj (hS_sub (Finset.mem_filter.mp (hf₂_mem v₂)).1)
          (h.symm ▸ hUR_sub v₁.2)
      · exact hne (by rw [Subtype.ext h])
  · rw [Finset.card_union_of_disjoint hM₁₂_disj, hM₁_card, hM₂_card]

/-! ### Part 2: Max-`P_out` + König Reduction (`split_graph_tuza_of_dbtl`) -/

/-- Set of unordered distinct pairs inside a clique `K : Finset V`. -/
def cliquePairs {V : Type*} [DecidableEq V] (K : Finset V) : Finset (Sym2 V) :=
  K.offDiag.image Sym2.mk.uncurry

private theorem mem_cliquePairs_mk_iff {V : Type*} [DecidableEq V] (K : Finset V) {u v : V} :
    s(u, v) ∈ cliquePairs K ↔ u ∈ K ∧ v ∈ K ∧ u ≠ v := by
  simp only [cliquePairs, Finset.mem_image, Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩

private theorem card_cliquePairs {V : Type*} [DecidableEq V] (K : Finset V) :
    (cliquePairs K).card = K.card.choose 2 := by
  simpa [cliquePairs] using Sym2.card_image_offDiag K

/-- Reduction (maximum cross packing plus König). Let `G` be a finite split graph with clique `K`
and independent set `Kᶜ`. If every simple graph `H` on `↥K` with
`2 * H.edgeFinset.card > K.card.choose 2` satisfies `SatisfiesDBTL H`, then `G` satisfies
Tuza's inequality: a packing bound `k` gives a triangle-free deletion of at most `2 * k` edges. -/
theorem split_graph_tuza_of_dbtl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V)
    (hK_clique : G.IsClique (K : Set V))
    (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (hDBTL : ∀ (H : SimpleGraph ↥K) [DecidableRel H.Adj],
      K.card.choose 2 < 2 * H.edgeFinset.card → SatisfiesDBTL H) :
    ∀ k : ℕ, (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k) := by
  classical
  intro k hk
  let I : Finset V := Finset.univ \ K
  have hdisj_KI : Disjoint K I := Finset.disjoint_sdiff
  have hI_mem : ∀ v, v ∈ I ↔ v ∉ K := fun v ↦ by simp [I]
  have hEK_sub_EG : cliquePairs K ⊆ G.edgeFinset := by
    intro e he
    cases e using Sym2.ind with
    | _ u v =>
      obtain ⟨huK, hvK, huv⟩ := (mem_cliquePairs_mk_iff K).mp he
      exact SimpleGraph.mem_edgeFinset.mpr (hK_clique huK hvK huv)
  -- A valid cross-matching tuple: f : ↥I → Finset (Sym2 V) where each f w is a matching in E(N(w) ∩ K),
  -- pairwise edge-disjoint across w ∈ I!
  let validTuple : (↥I → Finset (Sym2 V)) → Prop := fun f ↦
    (∀ w : ↥I, f w ⊆ cliquePairs (G.neighborFinset w.1 ∩ K)) ∧
    (∀ w : ↥I, ∀ e₁ ∈ f w, ∀ e₂ ∈ f w, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) ∧
    (∀ w₁ w₂ : ↥I, w₁ ≠ w₂ → Disjoint (f w₁) (f w₂))
  let allTuples : Finset (↥I → Finset (Sym2 V)) :=
    (Fintype.piFinset (fun _ : ↥I ↦ (cliquePairs K).powerset)).filter validTuple
  have hempty_valid : (fun _ : ↥I ↦ (∅ : Finset (Sym2 V))) ∈ allTuples := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.empty_mem_powerset _, ?_⟩
    exact ⟨fun _ ↦ Finset.empty_subset _, fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ _ ↦ Finset.disjoint_empty_left _⟩
  let totalSize : (↥I → Finset (Sym2 V)) → ℕ := fun f ↦ ∑ w : ↥I, (f w).card
  obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image allTuples totalSize ⟨_, hempty_valid⟩
  obtain ⟨hf_sub, hf_match, hf_pw⟩ := (Finset.mem_filter.mp hf_mem).2
  let M_used : Finset (Sym2 V) := Finset.univ.biUnion f
  have hM_used_sub : M_used ⊆ cliquePairs K := by
    intro e he
    obtain ⟨w, _, hew⟩ := Finset.mem_biUnion.mp he
    cases e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, huv⟩ := (mem_cliquePairs_mk_iff _).mp (hf_sub w hew)
      exact (mem_cliquePairs_mk_iff K).mpr ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2, huv⟩
  have hM_used_card : M_used.card = totalSize f := by
    dsimp only [M_used, totalSize]
    rw [Finset.card_biUnion (fun w₁ _ w₂ _ hne ↦ hf_pw w₁ w₂ hne)]
  -- Convert cross-matchings f into an edge-disjoint triangle packing P_out of G!
  let triOf : ↥I → Sym2 V → Finset V := fun w e ↦
    e.lift ⟨fun u v ↦ {w.1, u, v}, by intro u v; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  have htriOf_mk : ∀ (w : ↥I) (u v : V), triOf w s(u, v) = {w.1, u, v} := fun _ _ _ ↦ rfl
  let P_out : Finset (Finset V) :=
    (Finset.univ : Finset ↥I).biUnion (fun w ↦ (f w).image (triOf w))
  have htri_in_K_ne : ∀ (w : ↥I) {u v : V}, s(u, v) ∈ f w →
      w.1 ≠ u ∧ w.1 ≠ v ∧ u ≠ v ∧ G.Adj w.1 u ∧ G.Adj w.1 v ∧ G.Adj u v ∧ u ∈ K ∧ v ∈ K := by
    intro w u v hew
    obtain ⟨hu, hv, huv⟩ := (mem_cliquePairs_mk_iff _).mp (hf_sub w hew)
    rcases Finset.mem_inter.mp hu with ⟨hwu, huK⟩
    rcases Finset.mem_inter.mp hv with ⟨hwv, hvK⟩
    have hwu' : G.Adj w.1 u := (SimpleGraph.mem_neighborFinset G w.1 u).mp hwu
    have hwv' : G.Adj w.1 v := (SimpleGraph.mem_neighborFinset G w.1 v).mp hwv
    exact ⟨G.ne_of_adj hwu', G.ne_of_adj hwv', huv, hwu', hwv', hK_clique huK hvK huv, huK, hvK⟩
  have hP_out_pack : IsTrianglePacking G P_out := by
    refine ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨w, _, htw⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨e, hew, rfl⟩ := Finset.mem_image.mp htw
      cases e using Sym2.ind with
      | _ u v =>
        obtain ⟨hwu, hwv, huv, ha1, ha2, ha3, _, _⟩ := htri_in_K_ne w hew
        rw [htriOf_mk]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact ha1
          · exact ha2
          · exact ha1.symm
          · exact (hab rfl).elim
          · exact ha3
          · exact ha2.symm
          · exact ha3.symm
          · exact (hab rfl).elim
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [huv]
          · simp [hwu, hwv]
    · intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨w₁, _, ht1w⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₁)
      obtain ⟨e₁, he1, rfl⟩ := Finset.mem_image.mp ht1w
      obtain ⟨w₂, _, ht2w⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht₂)
      obtain ⟨e₂, he2, rfl⟩ := Finset.mem_image.mp ht2w
      cases e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        cases e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          obtain ⟨hw1u, hw1v, hu1v1, _, _, _, hu1K, hv1K⟩ := htri_in_K_ne w₁ he1
          obtain ⟨hw2u, hw2v, hu2v2, _, _, _, hu2K, hv2K⟩ := htri_in_K_ne w₂ he2
          rw [htriOf_mk, htriOf_mk] at hne ⊢
          by_cases hw : w₁ = w₂
          · subst hw
            have he_ne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦ by
              apply hne; rw [← htriOf_mk, ← htriOf_mk, h]
            have hdisj_e := hf_match w₁ s(u₁, v₁) he1 s(u₂, v₂) he2 he_ne
            have hinter : ({w₁.1, u₁, v₁} : Finset V) ∩ {w₁.1, u₂, v₂} = {w₁.1} := by
              ext z
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hz1 | hz1 | hz1, h2⟩
                · exact hz1
                · rcases h2 with h | h | h
                  · exact (hw1u (h.symm.trans hz1)).elim
                  · exact (hdisj_e z ⟨hz1 ▸ Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩).elim
                  · exact (hdisj_e z ⟨hz1 ▸ Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩).elim
                · rcases h2 with h | h | h
                  · exact (hw1v (h.symm.trans hz1)).elim
                  · exact (hdisj_e z ⟨hz1 ▸ Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩).elim
                  · exact (hdisj_e z ⟨hz1 ▸ Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩).elim
              · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
            rw [hinter, Finset.card_singleton]
          · -- Distinct w₁ ≠ w₂: cannot share w₁ or w₂ (in I, disjoint from K), and s(u₁, v₁) ≠ s(u₂, v₂)!
            have he_ne : s(u₁, v₁) ≠ s(u₂, v₂) := fun h ↦
              Finset.disjoint_left.mp (hf_pw w₁ w₂ hw) he1 (h ▸ he2)
            by_contra hgt
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (({w₁.1, u₁, v₁} : Finset V) ∩ {w₂.1, u₂, v₂}).card)
            rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
            rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
            have hnot_w1 : ∀ z, z ∈ ({w₂.1, u₂, v₂} : Finset V) → z ≠ w₁.1 := by
              intro z hz hEq; subst hEq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h | h | h
              · exact hw (Subtype.ext h)
              · exact (hI_mem _).mp w₁.2 (h ▸ hu2K)
              · exact (hI_mem _).mp w₁.2 (h ▸ hv2K)
            have ha_uv1 : a = u₁ ∨ a = v₁ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
              rcases ha1 with rfl | h
              · exact (hnot_w1 _ ha2 rfl).elim
              · exact h
            have hb_uv1 : b = u₁ ∨ b = v₁ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
              rcases hb1 with rfl | h
              · exact (hnot_w1 _ hb2 rfl).elim
              · exact h
            have hnot_w2 : ∀ z, z ∈ ({w₁.1, u₁, v₁} : Finset V) → z ≠ w₂.1 := by
              intro z hz hEq; subst hEq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h | h | h
              · exact hw (Subtype.ext h.symm)
              · exact (hI_mem _).mp w₂.2 (h ▸ hu1K)
              · exact (hI_mem _).mp w₂.2 (h ▸ hv1K)
            have ha_uv2 : a = u₂ ∨ a = v₂ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha2
              rcases ha2 with rfl | h
              · exact (hnot_w2 _ ha1 rfl).elim
              · exact h
            have hb_uv2 : b = u₂ ∨ b = v₂ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb2
              rcases hb2 with rfl | h
              · exact (hnot_w2 _ hb1 rfl).elim
              · exact h
            apply he_ne
            rcases ha_uv1 with rfl | rfl <;> rcases hb_uv1 with rfl | rfl
            · exact (hab rfl).elim
            · rcases ha_uv2 with rfl | rfl <;> rcases hb_uv2 with rfl | rfl
              · exact (hab rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hab rfl).elim
            · rcases ha_uv2 with rfl | rfl <;> rcases hb_uv2 with rfl | rfl
              · exact (hab rfl).elim
              · exact Sym2.eq_swap
              · rfl
              · exact (hab rfl).elim
            · exact (hab rfl).elim
  have hP_out_card : P_out.card = totalSize f := by
    have hdisj_img : ((Finset.univ : Finset ↥I) : Set ↥I).PairwiseDisjoint (fun w ↦ (f w).image (triOf w)) := by
      intro w₁ _ w₂ _ hne
      change Disjoint ((f w₁).image (triOf w₁)) ((f w₂).image (triOf w₂))
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨e₁, he1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, he2, heq⟩ := Finset.mem_image.mp h2
      cases e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        cases e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          obtain ⟨_, _, _, _, _, _, hu2K, hv2K⟩ := htri_in_K_ne w₂ he2
          have hw1_in : w₁.1 ∈ ({w₂.1, u₂, v₂} : Finset V) := by
            rw [← htriOf_mk w₂, heq, htriOf_mk]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
          rcases hw1_in with h | h | h
          · exact hne (Subtype.ext h)
          · exact (hI_mem _).mp w₁.2 (h ▸ hu2K)
          · exact (hI_mem _).mp w₁.2 (h ▸ hv2K)
    dsimp only [P_out, totalSize]
    rw [Finset.card_biUnion hdisj_img]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    refine Finset.card_image_of_injOn fun e₁ he1 e₂ he2 heq ↦ ?_
    cases e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      cases e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        obtain ⟨hw1u, hw1v, hu1v1, _, _, _, _, _⟩ := htri_in_K_ne w he1
        obtain ⟨hw2u, hw2v, hu2v2, _, _, _, _, _⟩ := htri_in_K_ne w he2
        rw [htriOf_mk, htriOf_mk] at heq
        have hu1_in : u₁ ∈ ({w.1, u₂, v₂} : Finset V) := by rw [← heq]; simp
        have hv1_in : v₁ ∈ ({w.1, u₂, v₂} : Finset V) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_in hv1_in
        rcases hu1_in with h | rfl | rfl
        · exact (hw1u h.symm).elim
        · rcases hv1_in with h | h | rfl
          · exact (hw1v h.symm).elim
          · exact (hu1v1 h.symm).elim
          · rfl
        · rcases hv1_in with h | rfl | h
          · exact (hw1v h.symm).elim
          · exact Sym2.eq_swap
          · exact (hu1v1 h.symm).elim
  -- CASE SPLIT on 2 * totalSize f ≥ K.card.choose 2 vs 2 * totalSize f < K.card.choose 2!
  by_cases hsat : K.card.choose 2 ≤ 2 * totalSize f
  · -- Case 1: Saturated! Deleting ALL of cliquePairs K destroys every triangle using ≤ 2 * |P_out| ≤ 2 * k!
    have hP_le : totalSize f ≤ k := hP_out_card ▸ hk P_out hP_out_pack
    refine ⟨cliquePairs K, fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hEK_sub_EG (Finset.mem_coe.mp he)),
      by rw [card_cliquePairs]; omega, ?_⟩
    intro t ht
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have ha1 := ht.isClique (by simp : p ∈ ({p, q, r} : Finset V)) (by simp) hpq
    have ha2 := ht.isClique (by simp : p ∈ ({p, q, r} : Finset V)) (by simp) hpr
    have ha3 := ht.isClique (by simp : q ∈ ({p, q, r} : Finset V)) (by simp) hqr
    rw [SimpleGraph.deleteEdges_adj] at ha1 ha2 ha3
    by_cases hp : p ∈ K <;> by_cases hq : q ∈ K <;> by_cases hr : r ∈ K
    · exact ha1.2 ((mem_cliquePairs_mk_iff K).mpr ⟨hp, hq, hpq⟩)
    · exact ha1.2 ((mem_cliquePairs_mk_iff K).mpr ⟨hp, hq, hpq⟩)
    · exact ha2.2 ((mem_cliquePairs_mk_iff K).mpr ⟨hp, hr, hpr⟩)
    · exact hI_indep hq hr hqr ha3.1
    · exact ha3.2 ((mem_cliquePairs_mk_iff K).mpr ⟨hq, hr, hqr⟩)
    · exact hI_indep hp hr hpr ha2.1
    · exact hI_indep hp hq hpq ha1.1
    · exact hI_indep hp hq hpq ha1.1
  · -- Case 2: Unsaturated! H_rem = K \ M_used has > C(|K|, 2)/2 edges -> apply DBTL + König!
    let H_rem : SimpleGraph ↥K :=
      { Adj := fun u v ↦ u ≠ v ∧ s(u.1, v.1) ∉ M_used
        symm := ⟨fun u v ⟨hne, hn⟩ ↦ ⟨hne.symm, by rw [Sym2.eq_swap]; exact hn⟩⟩
        loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩ }
    -- Count H_rem.edgeFinset.card = K.card.choose 2 - M_used.card!
    have hH_card : H_rem.edgeFinset.card + M_used.card = K.card.choose 2 := by
      have himg : H_rem.edgeFinset.image (Sym2.map Subtype.val) = cliquePairs K \ M_used := by
        ext e
        simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset, Finset.mem_sdiff]
        constructor
        · rintro ⟨e', he', rfl⟩
          cases e' using Sym2.ind with
          | _ u v =>
            exact ⟨(mem_cliquePairs_mk_iff K).mpr ⟨u.2, v.2, fun h ↦ he'.1 (Subtype.ext h)⟩, he'.2⟩
        · rintro ⟨heK, hnotM⟩
          cases e using Sym2.ind with
          | _ u v =>
            obtain ⟨huK, hvK, huv⟩ := (mem_cliquePairs_mk_iff K).mp heK
            exact ⟨s(⟨u, huK⟩, ⟨v, hvK⟩), ⟨fun h ↦ huv (congrArg Subtype.val h), hnotM⟩, rfl⟩
      have hinj : Function.Injective (Sym2.map (Subtype.val : ↥K → V)) :=
        Sym2.map.injective Subtype.val_injective
      have hc1 : H_rem.edgeFinset.card = (cliquePairs K \ M_used).card := by
        rw [← himg, Finset.card_image_of_injective _ hinj]
      rw [hc1, Finset.card_sdiff_add_card_eq_card hM_used_sub, card_cliquePairs]
    have hH_dense : K.card.choose 2 < 2 * H_rem.edgeFinset.card := by omega
    obtain ⟨A_K, P_in_K, hPin_pack, hDBTL_bound⟩ := hDBTL H_rem hH_dense
    -- Lift P_in_K to a triangle packing P_in of G disjoint from P_out!
    let P_in : Finset (Finset V) := P_in_K.image (fun t ↦ t.image Subtype.val)
    have hP_in_card : P_in.card = P_in_K.card := by
      refine Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ ?_)
      ext x
      have hx : x.1 ∈ t₁.image Subtype.val ↔ x.1 ∈ t₂.image Subtype.val := by rw [h]
      simpa [Finset.mem_image] using hx
    have hP_disj : Disjoint P_out P_in := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨w, _, htw⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨e, hew, rfl⟩ := Finset.mem_image.mp htw
      obtain ⟨tK, _, htK⟩ := Finset.mem_image.mp h2
      cases e using Sym2.ind with
      | _ u v =>
        have hw_in : w.1 ∈ tK.image Subtype.val := by rw [htK, htriOf_mk]; simp
        obtain ⟨x, _, hxw⟩ := Finset.mem_image.mp hw_in
        exact (hI_mem _).mp w.2 (hxw ▸ x.2)
    have hP_tot_pack : IsTrianglePacking G (P_out ∪ P_in) := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · exact hP_out_pack.1 t h1
        · obtain ⟨tK, htK, rfl⟩ := Finset.mem_image.mp h2
          have hcl := hPin_pack.1 tK htK
          refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
          · obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
            obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
            exact hK_clique a'.2 b'.2 hab
          · rw [Finset.card_image_of_injective _ Subtype.val_injective, hcl.card_eq]
      · intro t₁ ht₁ t₂ ht₂ hne
        rcases Finset.mem_union.mp (Finset.mem_coe.mp ht₁) with h1 | h1 <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp ht₂) with h2 | h2
        · exact hP_out_pack.2 h1 h2 hne
        · -- One in P_out (w, u, v with s(u, v) ∈ M_used), one in P_in (all pairs ∉ M_used): share ≤ 1 vertex!
          obtain ⟨w, _, htw⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨e, hew, rfl⟩ := Finset.mem_image.mp htw
          obtain ⟨tK, htK, rfl⟩ := Finset.mem_image.mp h2
          cases e using Sym2.ind with
          | _ u v =>
            obtain ⟨_, _, huv, _, _, _, _, _⟩ := htri_in_K_ne w hew
            rw [htriOf_mk]
            by_contra hgt
            obtain ⟨a, ha, b, hb, hab⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < (({w.1, u, v} : Finset V) ∩ tK.image Subtype.val).card)
            rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
            rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
            obtain ⟨a', ha't, rfl⟩ := Finset.mem_image.mp ha2
            obtain ⟨b', hb't, rfl⟩ := Finset.mem_image.mp hb2
            have ha_not_w : a'.1 ≠ w.1 := fun h ↦ (hI_mem _).mp w.2 (h ▸ a'.2)
            have hb_not_w : b'.1 ≠ w.1 := fun h ↦ (hI_mem _).mp w.2 (h ▸ b'.2)
            have hH_adj : H_rem.Adj a' b' :=
              (hPin_pack.1 tK htK).isClique ha't hb't (fun h ↦ hab (congrArg Subtype.val h))
            have hnotM : s(a'.1, b'.1) ∉ M_used := hH_adj.2
            have ha_uv : a'.1 = u ∨ a'.1 = v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
              exact ha1.elim (fun h ↦ (ha_not_w h).elim) id
            have hb_uv : b'.1 = u ∨ b'.1 = v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
              exact hb1.elim (fun h ↦ (hb_not_w h).elim) id
            apply hnotM
            have hinM : s(u, v) ∈ M_used := Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hew⟩
            rcases ha_uv with ha' | ha' <;> rcases hb_uv with hb' | hb'
            · exact (hab (ha'.trans hb'.symm)).elim
            · rw [ha', hb']; exact hinM
            · rw [ha', hb', Sym2.eq_swap]; exact hinM
            · exact (hab (ha'.trans hb'.symm)).elim
        · -- Symmetric: one in P_in, one in P_out
          rw [Finset.inter_comm]
          obtain ⟨w, _, htw⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨e, hew, rfl⟩ := Finset.mem_image.mp htw
          obtain ⟨tK, htK, rfl⟩ := Finset.mem_image.mp h1
          cases e using Sym2.ind with
          | _ u v =>
            rw [htriOf_mk]
            by_contra hgt
            obtain ⟨a, ha, b, hb, hab⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < (({w.1, u, v} : Finset V) ∩ tK.image Subtype.val).card)
            rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
            rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
            obtain ⟨a', ha't, rfl⟩ := Finset.mem_image.mp ha2
            obtain ⟨b', hb't, rfl⟩ := Finset.mem_image.mp hb2
            have ha_not_w : a'.1 ≠ w.1 := fun h ↦ (hI_mem _).mp w.2 (h ▸ a'.2)
            have hb_not_w : b'.1 ≠ w.1 := fun h ↦ (hI_mem _).mp w.2 (h ▸ b'.2)
            have hH_adj : H_rem.Adj a' b' :=
              (hPin_pack.1 tK htK).isClique ha't hb't (fun h ↦ hab (congrArg Subtype.val h))
            have hnotM : s(a'.1, b'.1) ∉ M_used := hH_adj.2
            have ha_uv : a'.1 = u ∨ a'.1 = v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha1
              exact ha1.elim (fun h ↦ (ha_not_w h).elim) id
            have hb_uv : b'.1 = u ∨ b'.1 = v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
              exact hb1.elim (fun h ↦ (hb_not_w h).elim) id
            apply hnotM
            have hinM : s(u, v) ∈ M_used := Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hew⟩
            rcases ha_uv with ha' | ha' <;> rcases hb_uv with hb' | hb'
            · exact (hab (ha'.trans hb'.symm)).elim
            · rw [ha', hb']; exact hinM
            · rw [ha', hb', Sym2.eq_swap]; exact hinM
            · exact (hab (ha'.trans hb'.symm)).elim
        · -- Both in P_in
          obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨t2, ht2, rfl⟩ := Finset.mem_image.mp h2
          have ht12 : t1 ≠ t2 := fun h ↦ hne (by rw [h])
          have hinter_eq : (t1.image Subtype.val) ∩ (t2.image Subtype.val) = (t1 ∩ t2).image Subtype.val :=
            (Finset.image_inter t1 t2 Subtype.val_injective).symm
          rw [hinter_eq, Finset.card_image_of_injective _ Subtype.val_injective]
          exact hPin_pack.2 ht1 ht2 ht12
    have hpack_le_k : totalSize f + P_in_K.card ≤ k := by
      have h := hk (P_out ∪ P_in) hP_tot_pack
      rw [Finset.card_union_of_disjoint hP_disj, hP_out_card, hP_in_card] at h
      exact h
    -- Build the transversal S = M_used ∪ S_rem ∪ ⋃_{w ∈ I} S_w via König + local-swap optimality!
    let A : Finset V := A_K.image Subtype.val
    let S_rem : Finset (Sym2 V) := (H_rem.edgeFinset \ cutEdges H_rem A_K).image (Sym2.map Subtype.val)
    have hS_rem_card : S_rem.card ≤ 2 * P_in_K.card :=
      (Finset.card_image_le).trans hDBTL_bound
    have hS_rem_sub : S_rem ⊆ cliquePairs K := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      cases e' using Sym2.ind with
      | _ u v =>
        have hadj : H_rem.Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he').1
        exact (mem_cliquePairs_mk_iff K).mpr ⟨u.2, v.2, fun h ↦ hadj.1 (Subtype.ext h)⟩
    -- Per-vertex König cover U_w of surviving bipartite clique graph B[N(w) ∩ K] with |U_w| ≤ |f w|!
    have hkonig_w : ∀ w : ↥I,
        ∃ U_w : Finset V,
          U_w ⊆ G.neighborFinset w.1 ∩ K ∧
          (∀ u ∈ G.neighborFinset w.1 ∩ K, ∀ v ∈ G.neighborFinset w.1 ∩ K,
            u ≠ v → s(u, v) ∉ M_used → s(u, v) ∉ S_rem → u ∈ U_w ∨ v ∈ U_w) ∧
          U_w.card ≤ (f w).card := by
      intro w
      let N_w := G.neighborFinset w.1 ∩ K
      let L_w := N_w ∩ A
      let R_w := N_w \ A
      have hdisj_LR : Disjoint L_w R_w := Finset.disjoint_left.mpr fun z h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      let adj_w : V → V → Prop := fun u v ↦ u ≠ v ∧ s(u, v) ∉ M_used ∧ s(u, v) ∉ S_rem
      obtain ⟨U_L, U_R, M_w, hUL_sub, hUR_sub, hcov_LR, hMw_edges, hMw_disj, hMw_card⟩ :=
        bipartite_konig_cover_and_matching L_w R_w hdisj_LR adj_w
      -- Show M_w.card ≤ (f w).card by replacing f w with M_w in allTuples (maximality of f)!
      have hMw_sub_Nw : M_w ⊆ cliquePairs N_w := by
        intro e he
        obtain ⟨u, huL, v, hvR, ⟨huv, _, _⟩, rfl⟩ := hMw_edges e he
        exact (mem_cliquePairs_mk_iff N_w).mpr
          ⟨(Finset.mem_inter.mp huL).1, (Finset.mem_sdiff.mp hvR).1, huv⟩
      have hMw_disj_Mused : Disjoint M_w M_used := by
        rw [Finset.disjoint_left]
        intro e heM heU
        obtain ⟨u, _, v, _, ⟨_, hnotU, _⟩, rfl⟩ := hMw_edges e heM
        exact hnotU heU
      let f' : ↥I → Finset (Sym2 V) := Function.update f w M_w
      have hf'_mem : f' ∈ allTuples := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun w' ↦ ?_, ?_, ?_, ?_⟩
        · by_cases hw' : w' = w
          · subst hw'; simp only [f', Function.update_self, Finset.mem_powerset]
            intro e he
            cases e using Sym2.ind with
            | _ u v =>
              obtain ⟨hu, hv, huv⟩ := (mem_cliquePairs_mk_iff N_w).mp (hMw_sub_Nw he)
              exact (mem_cliquePairs_mk_iff K).mpr ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2, huv⟩
          · simp only [f', Function.update_of_ne hw', Finset.mem_powerset]
            exact (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf_mem).1 w'))
        · intro w'
          by_cases hw' : w' = w
          · subst hw'; simp only [f', Function.update_self]; exact hMw_sub_Nw
          · simp only [f', Function.update_of_ne hw']; exact hf_sub w'
        · intro w'
          by_cases hw' : w' = w
          · subst hw'; simp only [f', Function.update_self]; exact hMw_disj
          · simp only [f', Function.update_of_ne hw']; exact hf_match w'
        · intro w₁ w₂ hne
          by_cases h1 : w₁ = w
          · subst h1
            have h2 : w₂ ≠ w₁ := hne.symm
            simp only [f', Function.update_self, Function.update_of_ne h2]
            exact Finset.disjoint_left.mpr fun e heM he2 ↦
              Finset.disjoint_left.mp hMw_disj_Mused heM (Finset.mem_biUnion.mpr ⟨w₂, Finset.mem_univ _, he2⟩)
          · by_cases h2 : w₂ = w
            · subst h2
              simp only [f', Function.update_self, Function.update_of_ne h1]
              exact Finset.disjoint_right.mpr fun e heM he1 ↦
                Finset.disjoint_left.mp hMw_disj_Mused heM (Finset.mem_biUnion.mpr ⟨w₁, Finset.mem_univ _, he1⟩)
            · simp only [f', Function.update_of_ne h1, Function.update_of_ne h2]
              exact hf_pw w₁ w₂ hne
      have hmax_f' := hf_max f' hf'_mem
      have htot_diff : totalSize f' + (f w).card = totalSize f + M_w.card := by
        dsimp only [totalSize]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w),
          ← Finset.add_sum_erase _ (fun x ↦ (f x).card) (Finset.mem_univ w)]
        have hcongr : ∑ x ∈ (Finset.univ : Finset ↥I).erase w, (f' x).card =
            ∑ x ∈ (Finset.univ : Finset ↥I).erase w, (f x).card :=
          Finset.sum_congr rfl fun x hx ↦ by
            simp only [f', Function.update_of_ne (Finset.mem_erase.mp hx).1]
        rw [hcongr]
        simp only [f', Function.update_self]
        omega
      have hMw_le : M_w.card ≤ (f w).card := by omega
      -- Show every surviving edge of N_w crosses (A, Aᶜ) and hence is hit by U_L ∪ U_R!
      refine ⟨U_L ∪ U_R, ?_, ?_, ?_⟩
      · exact Finset.union_subset (hUL_sub.trans Finset.inter_subset_left) (hUR_sub.trans Finset.sdiff_subset)
      · intro u huN v hvN huv hnotM hnotSrem
        have huK : u ∈ K := (Finset.mem_inter.mp huN).2
        have hvK : v ∈ K := (Finset.mem_inter.mp hvN).2
        let u' : ↥K := ⟨u, huK⟩
        let v' : ↥K := ⟨v, hvK⟩
        have hH_adj : H_rem.Adj u' v' := ⟨fun h ↦ huv (congrArg Subtype.val h), hnotM⟩
        have hcut : s(u', v') ∈ cutEdges H_rem A_K := by
          by_contra hnot_cut
          apply hnotSrem
          exact Finset.mem_image.mpr ⟨s(u', v'),
            Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH_adj, hnot_cut⟩, rfl⟩
        obtain ⟨_, hcross⟩ := (mem_cutEdges_mk_iff H_rem A_K).mp hcut
        have hmemA : ∀ x : ↥K, x.1 ∈ A ↔ x ∈ A_K := fun x ↦ by
          simp only [A, Finset.mem_image, Subtype.exists]
          refine ⟨fun ⟨y, hyK, hyA, hyx⟩ ↦ ?_, fun hx ↦ ⟨x.1, x.2, hx, rfl⟩⟩
          rcases x with ⟨xv, hxv⟩
          dsimp only at hyx
          subst hyx
          exact hyA
        rcases hcross with ⟨huA, hvNA⟩ | ⟨huNA, hvA⟩
        · have huA' : u ∈ A := (hmemA u').mpr huA
          have hvNA' : v ∉ A := fun h ↦ hvNA ((hmemA v').mp h)
          rcases hcov_LR u (Finset.mem_inter.mpr ⟨huN, huA'⟩) v (Finset.mem_sdiff.mpr ⟨hvN, hvNA'⟩)
              ⟨huv, hnotM, hnotSrem⟩ with hu | hv
          · exact Or.inl (Finset.mem_union_left _ hu)
          · exact Or.inr (Finset.mem_union_right _ hv)
        · have hvA' : v ∈ A := (hmemA v').mpr hvA
          have huNA' : u ∉ A := fun h ↦ huNA ((hmemA u').mp h)
          rcases hcov_LR v (Finset.mem_inter.mpr ⟨hvN, hvA'⟩) u (Finset.mem_sdiff.mpr ⟨huN, huNA'⟩)
              ⟨huv.symm, by rw [Sym2.eq_swap]; exact hnotM, by rw [Sym2.eq_swap]; exact hnotSrem⟩ with hv | hu
          · exact Or.inr (Finset.mem_union_left _ hv)
          · exact Or.inl (Finset.mem_union_right _ hu)
      · exact (Finset.card_union_le U_L U_R).trans (by omega)
    choose U_w hUw_sub hUw_cov hUw_card using hkonig_w
    let S_cross : Finset (Sym2 V) :=
      (Finset.univ : Finset ↥I).biUnion (fun w ↦ (U_w w).image (fun u ↦ s(w.1, u)))
    let S : Finset (Sym2 V) := (M_used ∪ S_rem) ∪ S_cross
    have hS_sub : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with hK | hC
      · rcases Finset.mem_union.mp hK with hM | hR
        · exact SimpleGraph.mem_edgeFinset.mp (hEK_sub_EG (hM_used_sub hM))
        · exact SimpleGraph.mem_edgeFinset.mp (hEK_sub_EG (hS_rem_sub hR))
      · obtain ⟨w, _, hew⟩ := Finset.mem_biUnion.mp hC
        obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hew
        exact (SimpleGraph.mem_neighborFinset G w.1 u).mp (Finset.mem_inter.mp (hUw_sub w huU)).1
    have hS_card : S.card ≤ 2 * k := by
      have h1 : S.card ≤ (M_used ∪ S_rem).card + S_cross.card := Finset.card_union_le _ _
      have h2 : (M_used ∪ S_rem).card ≤ M_used.card + S_rem.card := Finset.card_union_le _ _
      have h3 : S_cross.card ≤ ∑ w : ↥I, ((U_w w).image (fun u ↦ s(w.1, u))).card :=
        Finset.card_biUnion_le
      have h4 : ∑ w : ↥I, ((U_w w).image (fun u ↦ s(w.1, u))).card ≤ ∑ w : ↥I, (f w).card :=
        Finset.sum_le_sum fun w _ ↦ (Finset.card_image_le).trans (hUw_card w)
      dsimp only [totalSize] at hM_used_card hpack_le_k
      omega
    have hS_free : (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
      intro t ht
      obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
      have ha1 := ht.isClique (by simp : p ∈ ({p, q, r} : Finset V)) (by simp) hpq
      have ha2 := ht.isClique (by simp : p ∈ ({p, q, r} : Finset V)) (by simp) hpr
      have ha3 := ht.isClique (by simp : q ∈ ({p, q, r} : Finset V)) (by simp) hqr
      rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe] at ha1 ha2 ha3
      have hkill_mixed : ∀ {w u v : V}, w ∉ K → u ∈ K → v ∈ K → u ≠ v →
          G.Adj w u → G.Adj w v → s(w, u) ∉ S → s(w, v) ∉ S → s(u, v) ∉ S → False := by
        intro w u v hwNK huK hvK huv hwu hwv hns1 hns2 hns3
        let w' : ↥I := ⟨w, (hI_mem w).mpr hwNK⟩
        have hnotM : s(u, v) ∉ M_used := fun h ↦ hns3 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hnotR : s(u, v) ∉ S_rem := fun h ↦ hns3 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have huN : u ∈ G.neighborFinset w ∩ K :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w u).mpr hwu, huK⟩
        have hvN : v ∈ G.neighborFinset w ∩ K :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w v).mpr hwv, hvK⟩
        rcases hUw_cov w' u huN v hvN huv hnotM hnotR with huU | hvU
        · exact hns1 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨w', Finset.mem_univ _, Finset.mem_image.mpr ⟨u, huU, rfl⟩⟩))
        · exact hns2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨w', Finset.mem_univ _, Finset.mem_image.mpr ⟨v, hvU, rfl⟩⟩))
      by_cases hp : p ∈ K <;> by_cases hq : q ∈ K <;> by_cases hr : r ∈ K
      · -- All 3 in K: all 3 edges lie in cutEdges H_rem A_K -> 2-coloring contradiction!
        have hcross_of : ∀ {x y : V} (hx : x ∈ K) (hy : y ∈ K), x ≠ y → s(x, y) ∉ S →
            (⟨x, hx⟩ ∈ A_K ∧ ⟨y, hy⟩ ∉ A_K) ∨ (⟨x, hx⟩ ∉ A_K ∧ ⟨y, hy⟩ ∈ A_K) := by
          intro x y hx hy hxy hns
          have hnotM : s(x, y) ∉ M_used := fun h ↦ hns (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hnotR : s(x, y) ∉ S_rem := fun h ↦ hns (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hadjH : H_rem.Adj ⟨x, hx⟩ ⟨y, hy⟩ := ⟨fun h ↦ hxy (congrArg Subtype.val h), hnotM⟩
          have hcut : s(⟨x, hx⟩, ⟨y, hy⟩) ∈ cutEdges H_rem A_K := by
            by_contra hnc
            exact hnotR (Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩),
              Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadjH, hnc⟩, rfl⟩)
          exact ((mem_cutEdges_mk_iff H_rem A_K).mp hcut).2
        have c1 := hcross_of hp hq hpq ha1.2
        have c2 := hcross_of hp hr hpr ha2.2
        have c3 := hcross_of hq hr hqr ha3.2
        rcases c1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases c2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          rcases c3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact h2 h5
        · exact h4 h6
        · exact h3 h1
        · exact h3 h1
        · exact h1 h3
        · exact h1 h3
        · exact h6 h4
        · exact h5 h2
      · exact hkill_mixed hr hp hq hpq ha2.1.symm ha3.1.symm
          (by rw [Sym2.eq_swap]; exact ha2.2) (by rw [Sym2.eq_swap]; exact ha3.2) ha1.2
      · exact hkill_mixed hq hp hr hpr ha1.1.symm ha3.1
          (by rw [Sym2.eq_swap]; exact ha1.2) ha3.2 ha2.2
      · exact hI_indep hq hr hqr ha3.1
      · exact hkill_mixed hp hq hr hqr ha1.1 ha2.1 ha1.2 ha2.2 ha3.2
      · exact hI_indep hp hr hpr ha2.1
      · exact hI_indep hp hq hpq ha1.1
      · exact hI_indep hp hq hpq ha1.1
    exact ⟨S, hS_sub, hS_card, hS_free⟩

/-! ### Part 3: Pure 5-Line Proof of Erdős (1962) & `dbtl_of_nu_zero` -/

/-- **Erdős (1962) Structural Theorem (5-line vertex-max-degree proof):**
Every finite triangle-free graph `H` on `n = Fintype.card V` vertices that is NOT bipartite
(i.e. `∀ A : Finset V, cutEdges H A ≠ H.edgeFinset`) satisfies
`4 * H.edgeFinset.card ≤ (n - 1) ^ 2 + 4`. -/
theorem four_mul_edges_le_of_cliqueFree_three_not_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hfree : H.CliqueFree 3)
    (hnbip : ∀ A : Finset V, H.edgeFinset \ cutEdges H A ≠ ∅) :
    4 * H.edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 + 4 := by
  classical
  have hV_ne : (Finset.univ : Finset V).Nonempty := by
    by_contra hemp
    have hVe : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    apply hnbip ∅
    ext e
    simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false, not_and]
    cases e using Sym2.ind with
    | _ u v => exact (Finset.notMem_empty u (hVe ▸ Finset.mem_univ u)).elim
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ H.degree v) hV_ne
  set Δ : ℕ := H.degree v₀
  let A : Finset V := H.neighborFinset v₀
  let B : Finset V := Finset.univ \ A
  have hA_card : A.card = Δ := SimpleGraph.card_neighborFinset_eq_degree H v₀
  have hB_card : B.card = Fintype.card V - Δ := by
    dsimp only [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]
  have hΔ_le : Δ ≤ Fintype.card V - 1 := by
    have hsub : A ⊆ Finset.univ.erase v₀ := fun u hu ↦
      Finset.mem_erase.mpr ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset H v₀ u).mp hu)).symm, Finset.mem_univ u⟩
    have := Finset.card_le_card hsub
    rw [hA_card, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at this
    exact this
  -- A is independent because H is triangle-free!
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v := by
    intro u hu v hv huv
    have h1 : H.Adj v₀ u := (SimpleGraph.mem_neighborFinset H v₀ u).mp hu
    have h2 : H.Adj v₀ v := (SimpleGraph.mem_neighborFinset H v₀ v).mp hv
    apply hfree {v₀, u, v}
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact h1
      · exact h2
      · exact h1.symm
      · exact (hab rfl).elim
      · exact huv
      · exact h2.symm
      · exact huv.symm
      · exact (hab rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [H.ne_of_adj huv]
      · simp [H.ne_of_adj h1, H.ne_of_adj h2]
  -- Since (A, B) does not cut all edges and A is independent, ∃ edge s(x, y) inside B!
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr (hnbip A)
  cases e₀ using Sym2.ind with
  | _ x y =>
    obtain ⟨hxy_adj, ⟨hxA, hyA⟩ | ⟨hxNA, hyNA⟩⟩ := (mem_monoEdges_mk_iff H A).mp he₀
    · exact (hA_indep x hxA y hyA hxy_adj).elim
    · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxNA⟩
      have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNA⟩
      have hxy_ne : x ≠ y := H.ne_of_adj hxy_adj
      -- Cover H.edgeFinset by 3 sets:
      --  E1 = edges incident to B' = (B.erase x).erase y   (card ≤ (B.card - 2) * Δ)
      --  E2 = edges between {x, y} and A                   (card ≤ A.card = Δ, since N(x) ∩ N(y) = ∅!)
      --  E3 = {s(x, y)}                                    (card = 1)
      let B' : Finset V := (B.erase x).erase y
      let E1 : Finset (Sym2 V) := B'.biUnion (fun b ↦ (H.neighborFinset b).image (fun z ↦ s(b, z)))
      let E2 : Finset (Sym2 V) :=
        ((H.neighborFinset x ∩ A).image (fun z ↦ s(x, z))) ∪
        ((H.neighborFinset y ∩ A).image (fun z ↦ s(y, z)))
      let E3 : Finset (Sym2 V) := {s(x, y)}
      have hcov : H.edgeFinset ⊆ (E1 ∪ E2) ∪ E3 := by
        intro e he
        cases e using Sym2.ind with
        | _ u v =>
          have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          by_cases huB' : u ∈ B'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨u, huB', Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv, rfl⟩⟩))
          · by_cases hvB' : v ∈ B'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                ⟨v, hvB', Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr huv.symm, Sym2.eq_swap⟩⟩))
            · have hmem_Axy : ∀ z : V, z ∉ B' → z ∈ A ∨ z = x ∨ z = y := by
                intro z hz
                by_cases hzA : z ∈ A
                · exact Or.inl hzA
                · by_cases hzx : z = x
                  · exact Or.inr (Or.inl hzx)
                  · by_cases hzy : z = y
                    · exact Or.inr (Or.inr hzy)
                    · exact (hz (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr
                        ⟨hzx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzA⟩⟩⟩)).elim
              rcases hmem_Axy u huB' with huA | hux | huy <;>
              rcases hmem_Axy v hvB' with hvA | hvx | hvy
              · exact (hA_indep u huA v hvA huv).elim
              · rw [hvx] at huv ⊢
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset H x u).mpr huv.symm, huA⟩, Sym2.eq_swap⟩)))
              · rw [hvy] at huv ⊢
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset H y u).mpr huv.symm, huA⟩, Sym2.eq_swap⟩)))
              · rw [hux] at huv ⊢
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset H x v).mpr huv, hvA⟩, rfl⟩)))
              · rw [hux, hvx] at huv; exact (H.ne_of_adj huv rfl).elim
              · rw [hux, hvy]; exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
              · rw [huy] at huv ⊢
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset H y v).mpr huv, hvA⟩, rfl⟩)))
              · rw [huy, hvx]; exact Finset.mem_union_right _ (Finset.mem_singleton.mpr Sym2.eq_swap)
              · rw [huy, hvy] at huv; exact (H.ne_of_adj huv rfl).elim
      have hB'_card : B'.card = B.card - 2 := by
        dsimp only [B']
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy_ne.symm, hyB⟩),
          Finset.card_erase_of_mem hxB]
        omega
      have hB_ge2 : 2 ≤ B.card := by
        have hsub : ({x, y} : Finset V) ⊆ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hxy_ne] at this; exact this
      have hE1_le : E1.card ≤ (B.card - 2) * Δ := by
        calc
          E1.card ≤ ∑ b ∈ B', ((H.neighborFinset b).image (fun z ↦ s(b, z))).card := Finset.card_biUnion_le
          _ ≤ ∑ b ∈ B', (H.neighborFinset b).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ ≤ ∑ _b ∈ B', Δ := Finset.sum_le_sum fun b _ ↦ by
                rw [SimpleGraph.card_neighborFinset_eq_degree]
                exact hv₀_max b (Finset.mem_univ b)
          _ = B'.card * Δ := by simp
          _ = (B.card - 2) * Δ := by rw [hB'_card]
      have hE2_le : E2.card ≤ Δ := by
        have hdisj_xy : Disjoint (H.neighborFinset x ∩ A) (H.neighborFinset y ∩ A) := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have hxz : H.Adj x z := (SimpleGraph.mem_neighborFinset H x z).mp (Finset.mem_inter.mp hz1).1
          have hyz : H.Adj y z := (SimpleGraph.mem_neighborFinset H y z).mp (Finset.mem_inter.mp hz2).1
          apply hfree {x, y, z}
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact (hab rfl).elim
            · exact hxy_adj
            · exact hxz
            · exact hxy_adj.symm
            · exact (hab rfl).elim
            · exact hyz
            · exact hxz.symm
            · exact hyz.symm
            · exact (hab rfl).elim
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [H.ne_of_adj hyz]
            · simp [hxy_ne, H.ne_of_adj hxz]
        calc
          E2.card ≤ ((H.neighborFinset x ∩ A).image (fun z ↦ s(x, z))).card +
              ((H.neighborFinset y ∩ A).image (fun z ↦ s(y, z))).card := Finset.card_union_le _ _
          _ ≤ (H.neighborFinset x ∩ A).card + (H.neighborFinset y ∩ A).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = ((H.neighborFinset x ∩ A) ∪ (H.neighborFinset y ∩ A)).card :=
              (Finset.card_union_of_disjoint hdisj_xy).symm
          _ ≤ A.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          _ = Δ := hA_card
      have htot : H.edgeFinset.card ≤ (B.card - 2) * Δ + Δ + 1 := by
        calc
          H.edgeFinset.card ≤ ((E1 ∪ E2) ∪ E3).card := Finset.card_le_card hcov
          _ ≤ (E1 ∪ E2).card + E3.card := Finset.card_union_le _ _
          _ ≤ E1.card + E2.card + 1 := by
                have := Finset.card_union_le E1 E2
                have h3 : E3.card = 1 := Finset.card_singleton _
                omega
          _ ≤ (B.card - 2) * Δ + Δ + 1 := by omega
      -- Complete the square over ℤ: 4 * ((n - 1 - Δ) * Δ + 1) ≤ (n - 1)^2 + 4!
      have hZ : (4 * H.edgeFinset.card : ℤ) ≤ ((Fintype.card V - 1 : ℕ) : ℤ) ^ 2 + 4 := by
        have h1 : 1 ≤ Fintype.card V := by omega
        have h2 : Δ + 1 ≤ Fintype.card V := by omega
        have h3 : 2 ≤ Fintype.card V - Δ := by omega
        have htotZ : (H.edgeFinset.card : ℤ) ≤
            (((Fintype.card V : ℤ) - (Δ : ℤ) - 1) * (Δ : ℤ) + 1) := by
          have hnat : H.edgeFinset.card ≤ (Fintype.card V - Δ - 1) * Δ + 1 := by
            have hsub_eq : (B.card - 2) * Δ + Δ = (Fintype.card V - Δ - 1) * Δ := by
              rw [hB_card]
              have : Fintype.card V - Δ - 1 = (Fintype.card V - Δ - 2) + 1 := by omega
              rw [this, Nat.add_mul, one_mul]
            omega
          have hΔ_le : Δ ≤ Fintype.card V := by omega
          have h1_le : 1 ≤ Fintype.card V - Δ := by omega
          have hcast : (H.edgeFinset.card : ℤ) ≤ (((Fintype.card V - Δ - 1) * Δ + 1 : ℕ) : ℤ) := by
            exact_mod_cast hnat
          zify [hΔ_le, h1_le] at hcast
          linarith
        have hsq : (0 : ℤ) ≤ (2 * (Δ : ℤ) - ((Fintype.card V : ℤ) - 1)) ^ 2 := sq_nonneg _
        have hcast1 : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by
          zify [h1]
        rw [hcast1]
        nlinarith
      exact_mod_cast hZ

/-- Every triangle-free graph `H` on `n` vertices with `2 * H.edgeFinset.card > n.choose 2` is
bipartite, so `SatisfiesDBTL H` holds with `P = ∅`. -/
theorem dbtl_of_nu_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hfree : H.CliqueFree 3)
    (hdense : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card) :
    SatisfiesDBTL H := by
  classical
  have hex_bip : ∃ A : Finset V, H.edgeFinset \ cutEdges H A = ∅ := by
    by_contra hnone
    push Not at hnone
    have hub := four_mul_edges_le_of_cliqueFree_three_not_bipartite H hfree (fun A ↦ (hnone A).ne_empty)
    set n := Fintype.card V
    have h2ch : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h4m : n * (n - 1) + 2 ≤ 4 * H.edgeFinset.card := by omega
    have hne0123 : 4 ≤ n := by
      by_contra hlt
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with hn | hn | hn | hn
      · -- n = 0: edgeFinset = ∅, so A = ∅ leaves ∅ mono edges!
        apply (hnone ∅).ne_empty
        ext e; simp only [Finset.notMem_empty, iff_false]
        cases e using Sym2.ind with
        | _ u v =>
          intro hm
          have hle0 : Fintype.card V = 0 := hn
          have := Fintype.card_pos_iff.mpr ⟨u⟩
          omega
      · -- n = 1: edgeFinset = ∅, so A = ∅ leaves ∅ mono edges!
        apply (hnone ∅).ne_empty
        ext e; simp only [Finset.notMem_empty, iff_false]
        cases e using Sym2.ind with
        | _ u v =>
          intro hm
          obtain ⟨hadj, _⟩ := (mem_monoEdges_mk_iff H ∅).mp hm
          have hcard1 : (Finset.univ : Finset V).card = 1 := by rw [Finset.card_univ]; exact hn
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
          have hu : u = a := by have := Finset.mem_univ u; rw [ha, Finset.mem_singleton] at this; exact this
          have hv : v = a := by have := Finset.mem_univ v; rw [ha, Finset.mem_singleton] at this; exact this
          exact H.ne_of_adj hadj (hu.trans hv.symm)
      · -- n = 2: Finset.univ = {a, b}, so A = {a} cuts every edge!
        have hcard2 : (Finset.univ : Finset V).card = 2 := by rw [Finset.card_univ]; exact hn
        obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp hcard2
        apply (hnone {a}).ne_empty
        ext e; simp only [Finset.notMem_empty, iff_false]
        cases e using Sym2.ind with
        | _ u v =>
          intro hm
          obtain ⟨hadj, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩ := (mem_monoEdges_mk_iff H {a}).mp hm
          · simp only [Finset.mem_singleton] at huA hvA
            exact H.ne_of_adj hadj (huA.trans hvA.symm)
          · have hu_b : u = b := by
              have := Finset.mem_univ u; rw [huniv, Finset.mem_insert, Finset.mem_singleton] at this
              simp only [Finset.mem_singleton] at huNA
              exact this.resolve_left huNA
            have hv_b : v = b := by
              have := Finset.mem_univ v; rw [huniv, Finset.mem_insert, Finset.mem_singleton] at this
              simp only [Finset.mem_singleton] at hvNA
              exact this.resolve_left hvNA
            exact H.ne_of_adj hadj (hu_b.trans hv_b.symm)
      · -- n = 3: triangle-free means some pair is a non-edge; taking it as A makes H bipartite!
        have hcard3 : (Finset.univ : Finset V).card = 3 := by rw [Finset.card_univ]; exact hn
        obtain ⟨a, b, c, hab, hac, hbc, huniv⟩ := Finset.card_eq_three.mp hcard3
        have hno3 : ¬ (H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) := fun ⟨h1, h2, h3⟩ ↦ by
          apply hfree {a, b, c}
          refine ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hab, hac, hbc]⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (huv rfl).elim
          · exact h1
          · exact h2
          · exact h1.symm
          · exact (huv rfl).elim
          · exact h3
          · exact h2.symm
          · exact h3.symm
          · exact (huv rfl).elim
        have hcut_pair : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
            (Finset.univ : Finset V) = {x, y, z} → ¬ H.Adj x y →
            H.edgeFinset \ cutEdges H {x, y} = ∅ := by
          intro x y z hxy hxz hyz hu hna
          ext e
          simp only [Finset.notMem_empty, iff_false]
          cases e using Sym2.ind with
          | _ u v =>
            intro hm
            obtain ⟨hadj, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩ := (mem_monoEdges_mk_iff H {x, y}).mp hm
            · simp only [Finset.mem_insert, Finset.mem_singleton] at huA hvA
              rcases huA with rfl | rfl <;> rcases hvA with rfl | rfl
              · exact H.ne_of_adj hadj rfl
              · exact hna hadj
              · exact hna hadj.symm
              · exact H.ne_of_adj hadj rfl
            · have hu_eq : u = z := by
                have := Finset.mem_univ u; rw [hu] at this
                simp only [Finset.mem_insert, Finset.mem_singleton] at this huNA
                tauto
              have hv_eq : v = z := by
                have := Finset.mem_univ v; rw [hu] at this
                simp only [Finset.mem_insert, Finset.mem_singleton] at this hvNA
                tauto
              exact H.ne_of_adj hadj (hu_eq.trans hv_eq.symm)
        by_cases h1 : H.Adj a b
        · by_cases h2 : H.Adj a c
          · exact (hnone {b, c}).ne_empty (hcut_pair b c a hbc hab.symm hac.symm
              (by rw [huniv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) (fun h3 ↦ hno3 ⟨h1, h2, h3⟩))
          · exact (hnone {a, c}).ne_empty (hcut_pair a c b hac hab hbc.symm
              (by rw [huniv]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h2)
        · exact (hnone {a, b}).ne_empty (hcut_pair a b c hab hac hbc huniv h1)
    -- For n ≥ 4: check n = 4 (14 ≤ 13 false), n = 5 (22 ≤ 20 false), n ≥ 6 (n(n-1) + 2 > (n-1)^2 + 4)!
    have h4m_gt : (n - 1) ^ 2 + 4 < n * (n - 1) + 2 := by
      have h1 : 1 ≤ n := by omega
      have hZ : (((n - 1 : ℕ) : ℤ) ^ 2 + 4) < (n : ℤ) * ((n - 1 : ℕ) : ℤ) + 2 := by
        have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by zify [h1]
        rw [hcast]
        have hn4 : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hne0123
        nlinarith
      exact_mod_cast hZ
    omega
  obtain ⟨A, hA⟩ := hex_bip
  exact ⟨A, ∅, ⟨by simp, by simp⟩, by rw [hA]; simp⟩

/-! ### Part 4: Pure Structural Proof of `DBTL` for ALL `|V| ≤ 6` (Zero Brute Force!) -/

/-- Helper: every `n`-vertex graph has a bipartition with at most `(n/2).choose 2 + (n - n/2).choose 2`
monochromatic edges (`0, 0, 0, 1, 2, 4, 6` for `n = 0..6`). -/
private theorem exists_cut_mono_le_balanced {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ k.choose 2 + (Fintype.card V - k).choose 2 := by
  classical
  obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq (show k ≤ (Finset.univ : Finset V).card by simp [hk])
  refine ⟨A, ?_⟩
  let B : Finset V := Finset.univ \ A
  have hBcard : B.card = Fintype.card V - k := by
    dsimp only [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAcard]
  have hsub : H.edgeFinset \ cutEdges H A ⊆ cliquePairs A ∪ cliquePairs B := by
    intro e he
    cases e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩ := (mem_monoEdges_mk_iff H A).mp he
      · exact Finset.mem_union_left _ ((mem_cliquePairs_mk_iff A).mpr ⟨huA, hvA, H.ne_of_adj hadj⟩)
      · exact Finset.mem_union_right _ ((mem_cliquePairs_mk_iff B).mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huNA⟩,
           Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvNA⟩, H.ne_of_adj hadj⟩)
  calc
    (H.edgeFinset \ cutEdges H A).card ≤ (cliquePairs A ∪ cliquePairs B).card := Finset.card_le_card hsub
    _ ≤ (cliquePairs A).card + (cliquePairs B).card := Finset.card_union_le _ _
    _ = k.choose 2 + (Fintype.card V - k).choose 2 := by rw [card_cliquePairs, card_cliquePairs, hAcard, hBcard]

/-- Helper: on `n = 6` vertices, averaging over all `20` balanced `(3, 3)` cuts shows
`∃ A, 5 * (H.edgeFinset \ cutEdges H A).card ≤ 2 * H.edgeFinset.card` (so `m ≤ 12 ⇒ τ_bip ≤ 4`). -/
private theorem exists_cut_five_mul_mono_le_two_mul_edges_six {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (h6 : Fintype.card V = 6) :
    ∃ A : Finset V, 5 * (H.edgeFinset \ cutEdges H A).card ≤ 2 * H.edgeFinset.card := by
  classical
  let P3 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 3
  have hP3_card : P3.card = 20 := by
    dsimp only [P3]; rw [Finset.card_powersetCard, Finset.card_univ, h6]; decide
  have hP3_ne : P3.Nonempty := Finset.card_pos.mp (by omega)
  -- For every edge e = s(u, v), exactly 8 of the 20 3-subsets leave e monochromatic:
  -- 4 contain both u and v (pick 1 of the remaining 4 vertices), and 4 contain neither (pick 3 of 4)!
  have hedge_cnt : ∀ e ∈ H.edgeFinset,
      (P3.filter (fun A ↦ e ∈ H.edgeFinset \ cutEdges H A)).card = 8 := by
    intro e he
    cases e using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huv : u ≠ v := H.ne_of_adj hadj
      let rest : Finset V := (Finset.univ.erase u).erase v
      have hrest_card : rest.card = 4 := by
        dsimp only [rest]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h6]
      let S_both : Finset (Finset V) := rest.image (fun z ↦ insert u (insert v {z}))
      let S_none : Finset (Finset V) := rest.powersetCard 3
      have hdisj : Disjoint S_both S_none := by
        rw [Finset.disjoint_left]
        intro A h1 h2
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h1
        have huA : u ∈ rest := (Finset.mem_powersetCard.mp h2).1 (by simp)
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase huA)).1 rfl
      have hfilt_eq : P3.filter (fun A ↦ s(u, v) ∈ H.edgeFinset \ cutEdges H A) = S_both ∪ S_none := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_union, P3, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, mem_monoEdges_mk_iff, hadj, S_both, S_none, Finset.mem_image]
        constructor
        · rintro ⟨hA3, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩
          · left
            have hc1 : ((A.erase u).erase v).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvA⟩),
                Finset.card_erase_of_mem huA, hA3]
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
            have hz_mem : z ∈ (A.erase u).erase v := by rw [hz]; simp
            have hzv : z ≠ v := (Finset.mem_erase.mp hz_mem).1
            have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_mem)).1
            have hzA : z ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
            refine ⟨z, Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩, ?_⟩
            ext w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> assumption
            · intro hwA
              by_cases hwu : w = u
              · exact Or.inl hwu
              · by_cases hwv : w = v
                · exact Or.inr (Or.inl hwv)
                · have hwm : w ∈ (A.erase u).erase v :=
                    Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwA⟩⟩
                  rw [hz, Finset.mem_singleton] at hwm
                  exact Or.inr (Or.inr hwm)
          · right
            refine ⟨fun w hwA ↦ Finset.mem_erase.mpr ⟨fun h ↦ hvNA (h ▸ hwA),
              Finset.mem_erase.mpr ⟨fun h ↦ huNA (h ▸ hwA), Finset.mem_univ w⟩⟩, hA3⟩
        · rintro (⟨z, hz_rest, rfl⟩ | ⟨hsub, hA3⟩)
          · have hzv : z ≠ v := (Finset.mem_erase.mp hz_rest).1
            have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_rest)).1
            refine ⟨?_, Or.inl ⟨by simp, by simp⟩⟩
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hzv.symm]
            · simp [huv, hzu.symm]
          · refine ⟨hA3, Or.inr ⟨fun hu ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hsub hu))).1 rfl,
              fun hv ↦ (Finset.mem_erase.mp (hsub hv)).1 rfl⟩⟩
      have hcard_both : S_both.card = 4 := by
        rw [Finset.card_image_of_injOn, hrest_card]
        intro z₁ hz₁ z₂ hz₂ heq
        have hz1u : z₁ ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₁)).1
        have hz1v : z₁ ≠ v := (Finset.mem_erase.mp hz₁).1
        dsimp only at heq
        have hmem : z₁ ∈ insert u (insert v ({z₂} : Finset V)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact (hz1u h).elim
        · exact (hz1v h).elim
        · exact h
      have hcard_none : S_none.card = 4 := by
        dsimp only [S_none]; rw [Finset.card_powersetCard, hrest_card]; decide
      rw [hfilt_eq, Finset.card_union_of_disjoint hdisj, hcard_both, hcard_none]
  -- Double count ∑_{A ∈ P3} |(H.edgeFinset \ cutEdges H A)| = 8 * H.edgeFinset.card!
  have hsum : ∑ A ∈ P3, (H.edgeFinset \ cutEdges H A).card = 8 * H.edgeFinset.card := by
    calc
      ∑ A ∈ P3, (H.edgeFinset \ cutEdges H A).card
          = ∑ A ∈ P3, ∑ e ∈ H.edgeFinset, if e ∈ H.edgeFinset \ cutEdges H A then 1 else 0 := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [← Finset.card_filter]; congr 1; ext e
            simp only [Finset.mem_filter, Finset.mem_sdiff]
            tauto
      _ = ∑ e ∈ H.edgeFinset, ∑ A ∈ P3, if e ∈ H.edgeFinset \ cutEdges H A then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ e ∈ H.edgeFinset, (P3.filter (fun A ↦ e ∈ H.edgeFinset \ cutEdges H A)).card := by
            refine Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ _e ∈ H.edgeFinset, 8 := Finset.sum_congr rfl hedge_cnt
      _ = 8 * H.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨A₀, hA₀, hmin⟩ := Finset.exists_min_image P3 (fun A ↦ (H.edgeFinset \ cutEdges H A).card) hP3_ne
  have hle : 20 * (H.edgeFinset \ cutEdges H A₀).card ≤ 8 * H.edgeFinset.card := by
    calc
      20 * (H.edgeFinset \ cutEdges H A₀).card = ∑ _A ∈ P3, (H.edgeFinset \ cutEdges H A₀).card := by
        rw [Finset.sum_const, hP3_card, smul_eq_mul]
      _ ≤ ∑ A ∈ P3, (H.edgeFinset \ cutEdges H A).card := Finset.sum_le_sum hmin
      _ = 8 * H.edgeFinset.card := hsum
  exact ⟨A₀, by omega⟩

/-- Helper: on `n = 6` vertices, any graph with `≥ 13` edges contains `3` edge-disjoint triangles! -/
private theorem exists_three_packing_of_six_ge_thirteen {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h6 : Fintype.card V = 6) (hm : 13 ≤ H.edgeFinset.card) :
    ∃ P : Finset (Finset V), IsTrianglePacking H P ∧ P.card = 3 := by
  classical
  -- Complement edge set inside cliquePairs univ has card ≤ 2!
  have hsub : H.edgeFinset ⊆ cliquePairs (Finset.univ : Finset V) := fun e he ↦ by
    cases e using Sym2.ind with
    | _ u v =>
      exact (mem_cliquePairs_mk_iff _).mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)⟩
  let miss : Finset (Sym2 V) := cliquePairs (Finset.univ : Finset V) \ H.edgeFinset
  have hmiss_card : miss.card ≤ 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (cliquePairs (Finset.univ : Finset V)).card = 15 := by
      rw [card_cliquePairs, Finset.card_univ, h6]; decide
    dsimp only [miss]
    omega
  -- Helper: given a bijection e : Fin 6 ≃ V such that s(e i, e j) ∉ miss on the 9 edges of
  -- {0,1,2}, {0,3,4}, {1,3,5} (wait: 3 triangles!), construct the 3-packing!
  have hbuild : ∀ (v0 v1 v2 v3 v4 v5 : V),
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 → v0 ≠ v5 →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 →
      v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 → v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      H.Adj v0 v1 → H.Adj v0 v2 → H.Adj v1 v2 →
      H.Adj v0 v3 → H.Adj v0 v4 → H.Adj v3 v4 →
      H.Adj v1 v3 → H.Adj v1 v5 → H.Adj v3 v5 →
      ∃ P : Finset (Finset V), IsTrianglePacking H P ∧ P.card = 3 := by
    intro v0 v1 v2 v3 v4 v5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      a01 a02 a12 a03 a04 a34 a13 a15 a35
    let t1 : Finset V := {v0, v1, v2}
    let t2 : Finset V := {v0, v3, v4}
    let t3 : Finset V := {v1, v3, v5}
    have ht12 : t1 ≠ t2 := fun h ↦ by
      have : v1 ∈ t2 := by rw [← h]; simp [t1]
      simp [t2, h01.symm, h13, h14] at this
    have ht13 : t1 ≠ t3 := fun h ↦ by
      have : v0 ∈ t3 := by rw [← h]; simp [t1]
      simp [t3, h01, h03, h05] at this
    have ht23 : t2 ≠ t3 := fun h ↦ by
      have : v0 ∈ t3 := by rw [← h]; simp [t2]
      simp [t3, h01, h03, h05] at this
    have hcl : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → H.Adj a b → H.Adj a c → H.Adj b c →
        H.IsNClique 3 {a, b, c} := by
      intro a b c hab hac hbc h1 h2 h3
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hab, hac, hbc]⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact h1
      · exact h2
      · exact h1.symm
      · exact (hxy rfl).elim
      · exact h3
      · exact h2.symm
      · exact h3.symm
      · exact (hxy rfl).elim
    refine ⟨{t1, t2, t3}, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hcl h01 h02 h12 a01 a02 a12
      · exact hcl h03 h04 h34 a03 a04 a34
      · exact hcl h13 h15 h35 a13 a15 a35
    · intro s hs t ht hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
      have hi12 : (t1 ∩ t2).card ≤ 1 := by
        have : t1 ∩ t2 = {v0} := by
          ext z; simp only [Finset.mem_inter, t1, t2, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h | h | h⟩
            · rfl
            · exact (h03 h).elim
            · exact (h04 h).elim
            · exact (h01 h.symm).elim
            · exact (h13 h).elim
            · exact (h14 h).elim
            · exact (h02 h.symm).elim
            · exact (h23 h).elim
            · exact (h24 h).elim
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [this, Finset.card_singleton]
      have hi13 : (t1 ∩ t3).card ≤ 1 := by
        have : t1 ∩ t3 = {v1} := by
          ext z; simp only [Finset.mem_inter, t1, t3, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h | h | h⟩
            · exact (h01 h).elim
            · exact (h03 h).elim
            · exact (h05 h).elim
            · rfl
            · exact (h13 h).elim
            · exact (h15 h).elim
            · exact (h12 h.symm).elim
            · exact (h23 h).elim
            · exact (h25 h).elim
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
        rw [this, Finset.card_singleton]
      have hi23 : (t2 ∩ t3).card ≤ 1 := by
        have : t2 ∩ t3 = {v3} := by
          ext z; simp only [Finset.mem_inter, t2, t3, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h | h | h⟩
            · exact (h01 h).elim
            · exact (h03 h).elim
            · exact (h05 h).elim
            · exact (h13 h.symm).elim
            · rfl
            · exact (h35 h).elim
            · exact (h14 h.symm).elim
            · exact (h34 h.symm).elim
            · exact (h45 h).elim
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        rw [this, Finset.card_singleton]
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hi12
      · exact hi13
      · rw [Finset.inter_comm]; exact hi12
      · exact (hne rfl).elim
      · exact hi23
      · rw [Finset.inter_comm]; exact hi13
      · rw [Finset.inter_comm]; exact hi23
      · exact (hne rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ht23]
      · simp [ht12, ht13]
  -- Every missing edge is outside the 9 edges of {v0,v1,v2}, {v0,v3,4}, {v1,v3,v5} once we place
  -- the ≤ 2 missing edges onto the unused pairs {v2,v4}, {v2,v5}, {v4,v5}, {v0,v5}, {v1,v4}, {v2,v3}!
  -- In fact, the 6 unused pairs contain BOTH a disjoint pair (v2-v4, v0-v5) AND an adjacent pair (v2-v4, v2-v5)!
  -- So ANY ≤ 2 missing edges can be mapped into {v2-v4, v2-v5} (if sharing a vertex) or {v2-v4, v0-v5} (if disjoint)!
  have hadj_of_not_miss : ∀ {a b : V}, a ≠ b → s(a, b) ∉ miss → H.Adj a b := by
    intro a b hab hnm
    by_contra hna
    exact hnm (Finset.mem_sdiff.mpr
      ⟨(mem_cliquePairs_mk_iff _).mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩,
       fun h ↦ hna (SimpleGraph.mem_edgeFinset.mp h)⟩)
  -- Helper: complete any list of distinct vertices of length k ≤ 6 to all 6 distinct vertices!
  have hpick_rem : ∀ (S : Finset V) (m : ℕ), S.card = m → (Finset.univ \ S).card = 6 - m := fun S m hm ↦ by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, h6, hm]
  have hmiss_cases : miss.card = 0 ∨ miss.card = 1 ∨ miss.card = 2 := by omega
  rcases hmiss_cases with h0 | h1 | h2
  · have hme : miss = ∅ := Finset.card_eq_zero.mp h0
    let e : Fin 6 ≃ V := (Fintype.equivFinOfCardEq h6).symm
    exact hbuild (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)
      (by intro h; exact (by decide : (0 : Fin 6) ≠ 1) (e.injective h))
      (by intro h; exact (by decide : (0 : Fin 6) ≠ 2) (e.injective h))
      (by intro h; exact (by decide : (0 : Fin 6) ≠ 3) (e.injective h))
      (by intro h; exact (by decide : (0 : Fin 6) ≠ 4) (e.injective h))
      (by intro h; exact (by decide : (0 : Fin 6) ≠ 5) (e.injective h))
      (by intro h; exact (by decide : (1 : Fin 6) ≠ 2) (e.injective h))
      (by intro h; exact (by decide : (1 : Fin 6) ≠ 3) (e.injective h))
      (by intro h; exact (by decide : (1 : Fin 6) ≠ 4) (e.injective h))
      (by intro h; exact (by decide : (1 : Fin 6) ≠ 5) (e.injective h))
      (by intro h; exact (by decide : (2 : Fin 6) ≠ 3) (e.injective h))
      (by intro h; exact (by decide : (2 : Fin 6) ≠ 4) (e.injective h))
      (by intro h; exact (by decide : (2 : Fin 6) ≠ 5) (e.injective h))
      (by intro h; exact (by decide : (3 : Fin 6) ≠ 4) (e.injective h))
      (by intro h; exact (by decide : (3 : Fin 6) ≠ 5) (e.injective h))
      (by intro h; exact (by decide : (4 : Fin 6) ≠ 5) (e.injective h))
      (hadj_of_not_miss (by intro h; exact (by decide : (0 : Fin 6) ≠ 1) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (0 : Fin 6) ≠ 2) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (1 : Fin 6) ≠ 2) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (0 : Fin 6) ≠ 3) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (0 : Fin 6) ≠ 4) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (3 : Fin 6) ≠ 4) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (1 : Fin 6) ≠ 3) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (1 : Fin 6) ≠ 5) (e.injective h)) (by rw [hme]; simp))
      (hadj_of_not_miss (by intro h; exact (by decide : (3 : Fin 6) ≠ 5) (e.injective h)) (by rw [hme]; simp))
  · -- Exactly 1 missing edge s(a, b): place it at (v2, v4)!
    obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp h1
    have he₁_in : e₁ ∈ miss := by rw [he₁_eq]; simp
    cases e₁ using Sym2.ind with
    | _ v2 v4 =>
      have h24 : v2 ≠ v4 := ((mem_cliquePairs_mk_iff _).mp (Finset.mem_sdiff.mp he₁_in).1).2.2
      let rest : Finset V := Finset.univ \ {v2, v4}
      have hrc : rest.card = 4 := hpick_rem {v2, v4} 2 (Finset.card_pair h24)
      let f : Fin 4 ≃ ↥rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrc])).symm
      let v0 := (f 0).1; let v1 := (f 1).1; let v3 := (f 2).1; let v5 := (f 3).1
      have hne_rest : ∀ i j : Fin 4, i ≠ j → (f i).1 ≠ (f j).1 := fun i j hij h ↦
        hij (f.injective (Subtype.ext h))
      have hnot24 : ∀ i : Fin 4, (f i).1 ≠ v2 ∧ (f i).1 ≠ v4 := fun i ↦ by
        have hm := (Finset.mem_sdiff.mp (f i).2).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        exact hm
      have hne_miss : ∀ {x y : V}, x ≠ y → (x ≠ v2 ∧ x ≠ v4 ∨ y ≠ v2 ∧ y ≠ v4) → H.Adj x y := by
        intro x y hxy hdisj
        refine hadj_of_not_miss hxy (fun hm ↦ ?_)
        rw [he₁_eq, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
      exact hbuild v0 v1 v2 v3 v4 v5
        (hne_rest 0 1 (by decide)) (hnot24 0).1 (hne_rest 0 2 (by decide)) (hnot24 0).2 (hne_rest 0 3 (by decide))
        (hnot24 1).1 (hne_rest 1 2 (by decide)) (hnot24 1).2 (hne_rest 1 3 (by decide))
        (hnot24 2).1.symm h24 (hnot24 3).1.symm (hnot24 2).2 (hne_rest 2 3 (by decide)) (hnot24 3).2.symm
        (hne_miss (hne_rest 0 1 (by decide)) (Or.inl (hnot24 0)))
        (hne_miss (hnot24 0).1 (Or.inl (hnot24 0)))
        (hne_miss (hnot24 1).1 (Or.inl (hnot24 1)))
        (hne_miss (hne_rest 0 2 (by decide)) (Or.inl (hnot24 0)))
        (hne_miss (hnot24 0).2 (Or.inl (hnot24 0)))
        (hne_miss (hnot24 2).2 (Or.inl (hnot24 2)))
        (hne_miss (hne_rest 1 2 (by decide)) (Or.inl (hnot24 1)))
        (hne_miss (hne_rest 1 3 (by decide)) (Or.inl (hnot24 1)))
        (hne_miss (hne_rest 2 3 (by decide)) (Or.inl (hnot24 2)))
  · -- Exactly 2 missing edges e₁ ≠ e₂: either share a vertex (place at v2-v4, v2-v5) or disjoint (place at v2-v4, v0-v5)!
    obtain ⟨e₁, e₂, he12, hmiss_eq⟩ := Finset.card_eq_two.mp h2
    have he1_in : e₁ ∈ miss := by rw [hmiss_eq]; simp
    have he2_in : e₂ ∈ miss := by rw [hmiss_eq]; simp
    cases e₁ using Sym2.ind with
    | _ a b =>
      cases e₂ using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := ((mem_cliquePairs_mk_iff _).mp (Finset.mem_sdiff.mp he1_in).1).2.2
        have hcd : c ≠ d := ((mem_cliquePairs_mk_iff _).mp (Finset.mem_sdiff.mp he2_in).1).2.2
        -- Case split: do {a, b} and {c, d} share a vertex?
        by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
        · -- Share a vertex -> extract v2 (common), v4, v5 (the other two distinct endpoints)!
          have hex3 : ∃ v2 v4 v5 : V, v2 ≠ v4 ∧ v2 ≠ v5 ∧ v4 ≠ v5 ∧
              miss = {s(v2, v4), s(v2, v5)} := by
            rcases hshare with rfl | rfl | rfl | rfl
            · exact ⟨a, b, d, hab, hcd, fun h ↦ he12 (by rw [h]), hmiss_eq⟩
            · exact ⟨a, b, c, hab, hcd.symm, fun h ↦ he12 (by rw [h, Sym2.eq_swap]), by rw [hmiss_eq, Sym2.eq_swap (a := c)]⟩
            · exact ⟨b, a, d, hab.symm, hcd, fun h ↦ he12 (by rw [h, Sym2.eq_swap]), by rw [hmiss_eq, Sym2.eq_swap (a := a)]⟩
            · exact ⟨b, a, c, hab.symm, hcd.symm, fun h ↦ he12 (by rw [h]), by rw [hmiss_eq, Sym2.eq_swap (a := a), Sym2.eq_swap (a := c)]⟩
          obtain ⟨v2, v4, v5, h24, h25, h45, hmeq⟩ := hex3
          let rest : Finset V := Finset.univ \ {v2, v4, v5}
          have hc3 : ({v2, v4, v5} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [h45]
            · simp [h24, h25]
          have hrc : rest.card = 3 := hpick_rem {v2, v4, v5} 3 hc3
          let f : Fin 3 ≃ ↥rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrc])).symm
          let v0 := (f 0).1; let v1 := (f 1).1; let v3 := (f 2).1
          have hne_r : ∀ i j : Fin 3, i ≠ j → (f i).1 ≠ (f j).1 := fun i j hij h ↦
            hij (f.injective (Subtype.ext h))
          have hnot : ∀ i : Fin 3, (f i).1 ≠ v2 ∧ (f i).1 ≠ v4 ∧ (f i).1 ≠ v5 := fun i ↦ by
            have hm := (Finset.mem_sdiff.mp (f i).2).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            exact hm
          have hok : ∀ {x y : V}, x ≠ y → (x ≠ v2 ∧ x ≠ v4 ∧ x ≠ v5 ∨ y ≠ v2 ∧ y ≠ v4 ∧ y ≠ v5) → H.Adj x y := by
            intro x y hxy hd
            refine hadj_of_not_miss hxy (fun hm ↦ ?_)
            rw [hmeq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hm
            rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
            rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> contradiction
          exact hbuild v0 v1 v2 v3 v4 v5
            (hne_r 0 1 (by decide)) (hnot 0).1 (hne_r 0 2 (by decide)) (hnot 0).2.1 (hnot 0).2.2
            (hnot 1).1 (hne_r 1 2 (by decide)) (hnot 1).2.1 (hnot 1).2.2
            (hnot 2).1.symm h24 h25 (hnot 2).2.1 (hnot 2).2.2 h45
            (hok (hne_r 0 1 (by decide)) (Or.inl (hnot 0)))
            (hok (hnot 0).1 (Or.inl (hnot 0)))
            (hok (hnot 1).1 (Or.inl (hnot 1)))
            (hok (hne_r 0 2 (by decide)) (Or.inl (hnot 0)))
            (hok (hnot 0).2.1 (Or.inl (hnot 0)))
            (hok (hnot 2).2.1 (Or.inl (hnot 2)))
            (hok (hne_r 1 2 (by decide)) (Or.inl (hnot 1)))
            (hok (hnot 1).2.2 (Or.inl (hnot 1)))
            (hok (hnot 2).2.2 (Or.inl (hnot 2)))
        · -- Disjoint missing edges s(a, b), s(c, d): place at (v2, v4) and (v0, v5)!
          push Not at hshare
          rcases hshare with ⟨hac, had, hbc, hbd⟩
          let v2 := a; let v4 := b; let v0 := c; let v5 := d
          let rest : Finset V := Finset.univ \ {v2, v4, v0, v5}
          have hc4 : ({v2, v4, v0, v5} : Finset V).card = 4 := by
            dsimp only [v0, v2, v4, v5]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hcd]
            · simp [hbc, hbd]
            · simp [hab, hac, had]
          have hrc : rest.card = 2 := hpick_rem {v2, v4, v0, v5} 4 hc4
          let f : Fin 2 ≃ ↥rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrc])).symm
          let v1 := (f 0).1; let v3 := (f 1).1
          have h13 : v1 ≠ v3 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (f.injective (Subtype.ext h))
          have hnot : ∀ i : Fin 2, (f i).1 ≠ v2 ∧ (f i).1 ≠ v4 ∧ (f i).1 ≠ v0 ∧ (f i).1 ≠ v5 := fun i ↦ by
            have hm := (Finset.mem_sdiff.mp (f i).2).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            exact hm
          have hok_nm : ∀ {x y : V}, x ≠ y →
              s(x, y) ≠ s(v2, v4) → s(x, y) ≠ s(v0, v5) → H.Adj x y := fun hxy h1 h2 ↦
            hadj_of_not_miss hxy (by rw [hmiss_eq, Finset.mem_insert, Finset.mem_singleton]; tauto)
          have hne_pair : ∀ {x y p q : V}, (x ≠ p ∧ x ≠ q) ∨ (y ≠ p ∧ y ≠ q) → s(x, y) ≠ s(p, q) := by
            intro x y p q h heq
            rw [Sym2.eq_iff] at heq
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction
          exact hbuild v0 v1 v2 v3 v4 v5
            (hnot 0).2.2.1.symm hac.symm (hnot 1).2.2.1.symm hbc.symm hcd
            (hnot 0).1 h13 (hnot 0).2.1 (hnot 0).2.2.2
            (hnot 1).1.symm hab had (hnot 1).2.1 (hnot 1).2.2.2 hbd
            (hok_nm (hnot 0).2.2.1.symm (hne_pair (Or.inr ⟨(hnot 0).1, (hnot 0).2.1⟩))
              (hne_pair (Or.inr ⟨(hnot 0).2.2.1, (hnot 0).2.2.2⟩)))
            (hok_nm hac.symm (hne_pair (Or.inl ⟨hac.symm, hbc.symm⟩)) (hne_pair (Or.inr ⟨hac, had⟩)))
            (hok_nm (hnot 0).1 (hne_pair (Or.inl ⟨(hnot 0).1, (hnot 0).2.1⟩))
              (hne_pair (Or.inl ⟨(hnot 0).2.2.1, (hnot 0).2.2.2⟩)))
            (hok_nm (hnot 1).2.2.1.symm (hne_pair (Or.inr ⟨(hnot 1).1, (hnot 1).2.1⟩))
              (hne_pair (Or.inr ⟨(hnot 1).2.2.1, (hnot 1).2.2.2⟩)))
            (hok_nm hbc.symm (hne_pair (Or.inl ⟨hac.symm, hbc.symm⟩)) (hne_pair (Or.inr ⟨hbc, hbd⟩)))
            (hok_nm (hnot 1).2.1 (hne_pair (Or.inl ⟨(hnot 1).1, (hnot 1).2.1⟩))
              (hne_pair (Or.inl ⟨(hnot 1).2.2.1, (hnot 1).2.2.2⟩)))
            (hok_nm h13 (hne_pair (Or.inl ⟨(hnot 0).1, (hnot 0).2.1⟩))
              (hne_pair (Or.inl ⟨(hnot 0).2.2.1, (hnot 0).2.2.2⟩)))
            (hok_nm (hnot 0).2.2.2 (hne_pair (Or.inl ⟨(hnot 0).1, (hnot 0).2.1⟩))
              (hne_pair (Or.inl ⟨(hnot 0).2.2.1, (hnot 0).2.2.2⟩)))
            (hok_nm (hnot 1).2.2.2 (hne_pair (Or.inl ⟨(hnot 1).1, (hnot 1).2.1⟩))
              (hne_pair (Or.inl ⟨(hnot 1).2.2.1, (hnot 1).2.2.2⟩)))

/-- Unified structural lemma for `ν_3(H) = 1` on `|V| ≤ 6`: if `H` has a triangle `T = {u, v, w}`
and NO 2 edge-disjoint triangles, then `∃ A, (H.edgeFinset \ cutEdges H A).card ≤ 2`! -/
private theorem exists_cut_mono_le_two_of_no_two_packing_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V ≤ 6)
    (hno2 : ∀ P : Finset (Finset V), IsTrianglePacking H P → P.card ≤ 1)
    {u v w : V} (huv : H.Adj u v) (huw : H.Adj u w) (hvw : H.Adj v w) :
    ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ 2 := by
  classical
  have huv_ne : u ≠ v := H.ne_of_adj huv
  have huw_ne : u ≠ w := H.ne_of_adj huw
  have hvw_ne : v ≠ w := H.ne_of_adj hvw
  let ET : Finset (Sym2 V) := {s(u, v), s(u, w), s(v, w)}
  let F : SimpleGraph V := H.deleteEdges (ET : Set (Sym2 V))
  have hT_card : ({u, v, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw_ne]
    · simp [huv_ne, huw_ne]
  have hT_cl : H.IsNClique 3 {u, v, w} := by
    refine ⟨fun a ha b hb hab ↦ ?_, hT_card⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact huv
    · exact huw
    · exact huv.symm
    · exact (hab rfl).elim
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact (hab rfl).elim
  -- Helper: two edge-disjoint triangles in H contradict hno2!
  have hcontra2 : ∀ {t₁ t₂ : Finset V}, H.IsNClique 3 t₁ → H.IsNClique 3 t₂ →
      t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1 → False := by
    intro t₁ t₂ h1 h2 hne hinter
    have hpack : IsTrianglePacking H {t₁, t₂} := by
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hinter
        · rw [Finset.inter_comm]; exact hinter
        · exact (hab rfl).elim
    have hle := hno2 {t₁, t₂} hpack
    rw [Finset.card_pair hne] at hle
    omega
  -- F is triangle-free (any triangle in F is edge-disjoint from T = {u, v, w}!)
  have hF_free : F.CliqueFree 3 := by
    intro t ht
    have htH : H.IsNClique 3 t := ht.mono (H.deleteEdges_le _)
    have hinter : (t ∩ {u, v, w}).card ≤ 1 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (t ∩ {u, v, w}).card)
      rcases Finset.mem_inter.mp ha with ⟨hat, haT⟩
      rcases Finset.mem_inter.mp hb with ⟨hbt, hbT⟩
      have hadjF := ht.isClique hat hbt hab
      rw [SimpleGraph.deleteEdges_adj] at hadjF
      apply hadjF.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at haT hbT
      simp only [ET, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases haT with rfl | rfl | rfl <;> rcases hbT with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
      · exact (hab rfl).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact (hab rfl).elim
    have hne : t ≠ {u, v, w} := fun h ↦ by
      rw [h, Finset.inter_self, hT_card] at hinter; omega
    exact hcontra2 htH hT_cl hne hinter
  -- Helper: two distinct vertices b₁, b₂ ∉ {u, v, w} cannot cover two distinct pairs of {u, v, w} in H!
  have hno_two_bases : ∀ {b₁ b₂ x₁ y₁ x₂ y₂ : V}, b₁ ≠ b₂ →
      b₁ ∉ ({u, v, w} : Finset V) → b₂ ∉ ({u, v, w} : Finset V) →
      x₁ ∈ ({u, v, w} : Finset V) → y₁ ∈ ({u, v, w} : Finset V) → x₁ ≠ y₁ →
      x₂ ∈ ({u, v, w} : Finset V) → y₂ ∈ ({u, v, w} : Finset V) → x₂ ≠ y₂ →
      s(x₁, y₁) ≠ s(x₂, y₂) →
      H.Adj b₁ x₁ → H.Adj b₁ y₁ → H.Adj b₂ x₂ → H.Adj b₂ y₂ → False := by
    intro b₁ b₂ x₁ y₁ x₂ y₂ hb12 hb1 hb2 hx1 hy1 hxy1 hx2 hy2 hxy2 hne_e ha1 ha2 ha3 ha4
    have hcl_b : ∀ {b x y : V}, b ∉ ({u, v, w} : Finset V) →
        x ∈ ({u, v, w} : Finset V) → y ∈ ({u, v, w} : Finset V) → x ≠ y →
        H.Adj b x → H.Adj b y → H.IsNClique 3 {b, x, y} := by
      intro b x y hb hx hy hxy hbx hby
      have hxy_adj : H.Adj x y := hT_cl.isClique hx hy hxy
      refine ⟨fun p hp q hq hpq ↦ ?_, by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hxy, H.ne_of_adj hbx, H.ne_of_adj hby]⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact hbx
      · exact hby
      · exact hbx.symm
      · exact (hpq rfl).elim
      · exact hxy_adj
      · exact hby.symm
      · exact hxy_adj.symm
      · exact (hpq rfl).elim
    have hcl1 := hcl_b hb1 hx1 hy1 hxy1 ha1 ha2
    have hcl2 := hcl_b hb2 hx2 hy2 hxy2 ha3 ha4
    have ht_ne : ({b₁, x₁, y₁} : Finset V) ≠ {b₂, x₂, y₂} := fun h ↦ by
      have hm : b₁ ∈ ({b₂, x₂, y₂} : Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hb12 rfl
      · exact hb1 hx2
      · exact hb1 hy2
    have hinter : (({b₁, x₁, y₁} : Finset V) ∩ {b₂, x₂, y₂}).card ≤ 1 := by
      by_contra hgt
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (({b₁, x₁, y₁} : Finset V) ∩ {b₂, x₂, y₂}).card)
      rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
      have hnot_b1 : ∀ z ∈ ({b₂, x₂, y₂} : Finset V), z ≠ b₁ := fun z hz hEq ↦ by
        subst hEq; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hb12 rfl
        · exact hb1 hx2
        · exact hb1 hy2
      have hnot_b2 : ∀ z ∈ ({b₁, x₁, y₁} : Finset V), z ≠ b₂ := fun z hz hEq ↦ by
        subst hEq; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hb12 rfl
        · exact hb2 hx1
        · exact hb2 hy1
      have hp_xy1 : p = x₁ ∨ p = y₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
        exact hp1.elim (fun h ↦ (hnot_b1 _ hp2 h).elim) id
      have hq_xy1 : q = x₁ ∨ q = y₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
        exact hq1.elim (fun h ↦ (hnot_b1 _ hq2 h).elim) id
      have hp_xy2 : p = x₂ ∨ p = y₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2
        exact hp2.elim (fun h ↦ (hnot_b2 _ hp1 h).elim) id
      have hq_xy2 : q = x₂ ∨ q = y₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq2
        exact hq2.elim (fun h ↦ (hnot_b2 _ hq1 h).elim) id
      apply hne_e
      rcases hp_xy1 with rfl | rfl <;> rcases hq_xy1 with rfl | rfl
      · exact (hpq rfl).elim
      · rcases hp_xy2 with rfl | rfl <;> rcases hq_xy2 with rfl | rfl
        · exact (hpq rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hpq rfl).elim
      · rcases hp_xy2 with rfl | rfl <;> rcases hq_xy2 with rfl | rfl
        · exact (hpq rfl).elim
        · exact Sym2.eq_swap
        · rfl
        · exact (hpq rfl).elim
      · exact (hpq rfl).elim
    exact hcontra2 hcl1 hcl2 ht_ne hinter
  -- Helper: if (A, Aᶜ) leaves at most m_F mono edges in F and NOT all 3 of {u,v,w} on the same side,
  -- then (A, Aᶜ) leaves at most m_F + 1 mono edges in H!
  have hsplit_T_le : ∀ (A : Finset V),
      ¬ ((u ∈ A ∧ v ∈ A ∧ w ∈ A) ∨ (u ∉ A ∧ v ∉ A ∧ w ∉ A)) →
      (H.edgeFinset \ cutEdges H A).card ≤ (F.edgeFinset \ cutEdges F A).card + 1 := by
    intro A hsplit
    have hsub : H.edgeFinset \ cutEdges H A ⊆
        (F.edgeFinset \ cutEdges F A) ∪ (ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A)) := by
      intro e he
      by_cases heT : e ∈ ET
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heT, he⟩)
      · apply Finset.mem_union_left
        cases e using Sym2.ind with
        | _ a b =>
          obtain ⟨hadj, hmono⟩ := (mem_monoEdges_mk_iff H A).mp he
          exact (mem_monoEdges_mk_iff F A).mpr
            ⟨(SimpleGraph.deleteEdges_adj).mpr ⟨hadj, Finset.mem_coe.not.mpr heT⟩, hmono⟩
    have hET_le : (ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A)).card ≤ 1 := by
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> by_cases hwA : w ∈ A
      · exact (hsplit (Or.inl ⟨huA, hvA, hwA⟩)).elim
      · have hsub1 : ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A) ⊆ {s(u, v)} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, hmono⟩
          simp only [ET, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with rfl | rfl | rfl
          · exact Finset.mem_singleton_self _
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub1 : ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A) ⊆ {s(u, w)} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, hmono⟩
          simp only [ET, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with rfl | rfl | rfl
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exact Finset.mem_singleton_self _
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub1 : ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A) ⊆ {s(v, w)} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, hmono⟩
          simp only [ET, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with rfl | rfl | rfl
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub1 : ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A) ⊆ {s(v, w)} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, hmono⟩
          simp only [ET, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with rfl | rfl | rfl
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub1 : ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A) ⊆ {s(u, w)} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, hmono⟩
          simp only [ET, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with rfl | rfl | rfl
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exact Finset.mem_singleton_self _
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub1 : ET.filter (fun e ↦ e ∈ H.edgeFinset \ cutEdges H A) ⊆ {s(u, v)} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heT, hmono⟩
          simp only [ET, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with rfl | rfl | rfl
          · exact Finset.mem_singleton_self _
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
          · exfalso; obtain ⟨_, h⟩ := (mem_monoEdges_mk_iff H A).mp hmono; tauto
        exact (Finset.card_le_card hsub1).trans (by simp)
      · exact (hsplit (Or.inr ⟨huA, hvA, hwA⟩)).elim
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  -- CASE SPLIT: Is F bipartite?
  by_cases hFbip : ∃ A : Finset V, F.edgeFinset \ cutEdges F A = ∅
  · -- Case A: F is bipartite with bipartition A!
    obtain ⟨A, hA_F⟩ := hFbip
    by_cases hT_same : (u ∈ A ∧ v ∈ A ∧ w ∈ A) ∨ (u ∉ A ∧ v ∉ A ∧ w ∉ A)
    · -- WLOG {u, v, w} ⊆ A' (take A' = A or univ \ A)
      have hex_A' : ∃ A' : Finset V, F.edgeFinset \ cutEdges F A' = ∅ ∧ u ∈ A' ∧ v ∈ A' ∧ w ∈ A' := by
        rcases hT_same with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
        · exact ⟨A, hA_F, hu, hv, hw⟩
        · refine ⟨Finset.univ \ A, ?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩
          ext e
          simp only [Finset.notMem_empty, iff_false]
          cases e using Sym2.ind with
          | _ a b =>
            intro hm
            obtain ⟨hadj, hmono⟩ := (mem_monoEdges_mk_iff F (Finset.univ \ A)).mp hm
            have hmA : s(a, b) ∈ F.edgeFinset \ cutEdges F A := by
              rw [mem_monoEdges_mk_iff]; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hmono
              exact ⟨hadj, hmono.symm⟩
            rw [hA_F] at hmA; exact Finset.notMem_empty _ hmA
      obtain ⟨A', hA'F, huA', hvA', hwA'⟩ := hex_A'
      let B' : Finset V := Finset.univ \ A'
      have hB'_le3 : B'.card ≤ 3 := by
        have hsub : ({u, v, w} : Finset V) ⊆ A' := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hA'ge3 : 3 ≤ A'.card := hT_card ▸ Finset.card_le_card hsub
        dsimp only [B']
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ]
        omega
      -- Show ∃ t ∈ {u, v, w} with (H.neighborFinset t ∩ B').card ≤ 1!
      have hex_low : ∃ t ∈ ({u, v, w} : Finset V), (F.neighborFinset t ∩ B').card ≤ 1 := by
        by_contra hall_ge2
        push Not at hall_ge2
        have hsum_ge6 : 6 ≤ ∑ b ∈ B', (F.neighborFinset b ∩ {u, v, w}).card := by
          have hdouble : ∑ t ∈ ({u, v, w} : Finset V), (F.neighborFinset t ∩ B').card =
              ∑ b ∈ B', (F.neighborFinset b ∩ {u, v, w}).card := by
            have hL : ∑ t ∈ ({u, v, w} : Finset V), (F.neighborFinset t ∩ B').card =
                ∑ t ∈ ({u, v, w} : Finset V), ∑ b ∈ B', if F.Adj t b then 1 else 0 :=
              Finset.sum_congr rfl fun t _ ↦ by
                rw [← Finset.card_filter]; congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
            have hR : ∑ b ∈ B', (F.neighborFinset b ∩ {u, v, w}).card =
                ∑ b ∈ B', ∑ t ∈ ({u, v, w} : Finset V), if F.Adj b t then 1 else 0 :=
              Finset.sum_congr rfl fun b _ ↦ by
                rw [← Finset.card_filter]; congr 1; ext t; simp [SimpleGraph.mem_neighborFinset, and_comm]
            rw [hL, hR, Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ by simp [F.adj_comm]
          rw [← hdouble]
          calc
            6 = ∑ _t ∈ ({u, v, w} : Finset V), 2 := by rw [Finset.sum_const, hT_card]; decide
            _ ≤ ∑ t ∈ ({u, v, w} : Finset V), (F.neighborFinset t ∩ B').card :=
                Finset.sum_le_sum fun t ht ↦ hall_ge2 t ht
        -- Pick two distinct vertices b₁, b₂ ∈ B' with (N_F(b) ∩ T).card ≥ 2!
        let Bhi : Finset V := B'.filter (fun b ↦ 2 ≤ (F.neighborFinset b ∩ {u, v, w}).card)
        have hBhi_ge2 : 2 ≤ Bhi.card := by
          by_contra hlt2
          have hle5 : ∑ b ∈ B', (F.neighborFinset b ∩ {u, v, w}).card ≤ 5 := by
            have hsplit : ∑ b ∈ B', (F.neighborFinset b ∩ {u, v, w}).card =
                (∑ b ∈ Bhi, (F.neighborFinset b ∩ {u, v, w}).card) +
                ∑ b ∈ B' \ Bhi, (F.neighborFinset b ∩ {u, v, w}).card := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
            have h1 : ∑ b ∈ Bhi, (F.neighborFinset b ∩ {u, v, w}).card ≤ 3 * Bhi.card := by
              calc ∑ b ∈ Bhi, (F.neighborFinset b ∩ {u, v, w}).card ≤ ∑ _b ∈ Bhi, 3 :=
                    Finset.sum_le_sum fun b _ ↦ (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
                _ = 3 * Bhi.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            have h2 : ∑ b ∈ B' \ Bhi, (F.neighborFinset b ∩ {u, v, w}).card ≤ (B' \ Bhi).card := by
              calc ∑ b ∈ B' \ Bhi, (F.neighborFinset b ∩ {u, v, w}).card ≤ ∑ _b ∈ B' \ Bhi, 1 :=
                    Finset.sum_le_sum fun b hb ↦ by
                      rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbnot⟩
                      have : ¬ 2 ≤ (F.neighborFinset b ∩ {u, v, w}).card := fun h ↦
                        hbnot (Finset.mem_filter.mpr ⟨hbB, h⟩)
                      omega
                _ = (B' \ Bhi).card := by simp
            have h3 := Finset.card_sdiff_add_card_eq_card (show Bhi ⊆ B' from Finset.filter_subset _ _)
            omega
          omega
        -- Find b₁ ≠ b₂ in Bhi whose neighborhoods in T don't both equal the exact same 2-element subset!
        have hex_pair : ∃ b₁ ∈ Bhi, ∃ b₂ ∈ Bhi, b₁ ≠ b₂ ∧
            ∃ x₁ ∈ F.neighborFinset b₁ ∩ {u, v, w}, ∃ y₁ ∈ F.neighborFinset b₁ ∩ {u, v, w},
            ∃ x₂ ∈ F.neighborFinset b₂ ∩ {u, v, w}, ∃ y₂ ∈ F.neighborFinset b₂ ∩ {u, v, w},
              x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ s(x₁, y₁) ≠ s(x₂, y₂) := by
          obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < Bhi.card)
          have hnb : ∀ b ∈ Bhi, 2 ≤ (F.neighborFinset b ∩ {u, v, w}).card := fun b hb ↦
            (Finset.mem_filter.mp hb).2
          -- If some b ∈ Bhi has card = 3, pair it with any other b' ∈ Bhi!
          by_cases h3 : ∃ b ∈ Bhi, (F.neighborFinset b ∩ {u, v, w}).card = 3
          · obtain ⟨ba, hba, hba3⟩ := h3
            have hba_eq : F.neighborFinset ba ∩ {u, v, w} = {u, v, w} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            obtain ⟨bb, hbb, hba_ne_bb⟩ : ∃ bb ∈ Bhi, ba ≠ bb := by
              by_cases h : ba = b₁
              · exact ⟨b₂, hb₂, h ▸ hb12⟩
              · exact ⟨b₁, hb₁, h⟩
            obtain ⟨x₂, hx2, y₂, hy2, hxy2⟩ := Finset.one_lt_card.mp
              (show 1 < (F.neighborFinset bb ∩ {u, v, w}).card by have := hnb bb hbb; omega)
            -- Pick a pair {x₁, y₁} in {u, v, w} distinct from {x₂, y₂}!
            have hex_diff : ∃ x₁ ∈ ({u, v, w} : Finset V), ∃ y₁ ∈ ({u, v, w} : Finset V),
                x₁ ≠ y₁ ∧ s(x₁, y₁) ≠ s(x₂, y₂) := by
              have hne_all : ∃ z ∈ ({u, v, w} : Finset V), z ≠ x₂ ∧ z ≠ y₂ := by
                by_contra hnone; push Not at hnone
                have hsub : ({u, v, w} : Finset V) ⊆ {x₂, y₂} := fun z hz ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact if h : z = x₂ then Or.inl h else Or.inr (hnone z hz h)
                have := Finset.card_le_card hsub
                rw [Finset.card_pair hxy2, hT_card] at this; omega
              obtain ⟨z, hzT, hzx2, hzy2⟩ := hne_all
              refine ⟨z, hzT, x₂, (Finset.mem_inter.mp hx2).2, hzx2, fun heq ↦ ?_⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
            obtain ⟨x₁, hx1, y₁, hy1, hxy1, hne_e⟩ := hex_diff
            exact ⟨ba, hba, bb, hbb, hba_ne_bb, x₁, hba_eq.symm ▸ hx1, y₁, hba_eq.symm ▸ hy1,
              x₂, hx2, y₂, hy2, hxy1, hxy2, hne_e⟩
          · -- All b ∈ Bhi have card = 2; can they ALL share the exact same 2-subset?
            -- NO, because every t ∈ {u, v, w} has ≥ 2 neighbors in B' (and since |B'| ≤ 3 and sum ≥ 6, Bhi = B' has card 3, so some two must differ!)
            push Not at h3
            have hBhi_all_eq2 : ∀ b ∈ Bhi, (F.neighborFinset b ∩ {u, v, w}).card = 2 := fun b hb ↦ by
              have hge := hnb b hb
              have hle : (F.neighborFinset b ∩ {u, v, w}).card ≤ 3 :=
                (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
              have hne3 := h3 b hb
              omega
            have hex_diff_nb : ∃ ba ∈ Bhi, ∃ bb ∈ Bhi,
                F.neighborFinset ba ∩ {u, v, w} ≠ F.neighborFinset bb ∩ {u, v, w} := by
              by_contra hall_same
              push Not at hall_same
              -- All b ∈ Bhi have the exact same 2-element subset S₀ = N_F(b₁) ∩ T!
              let S₀ := F.neighborFinset b₁ ∩ {u, v, w}
              have hS₀_card : S₀.card = 2 := hBhi_all_eq2 b₁ hb₁
              obtain ⟨t₀, ht₀T, ht₀_notS₀⟩ : ∃ t₀ ∈ ({u, v, w} : Finset V), t₀ ∉ S₀ := by
                by_contra hnone; push Not at hnone
                have := Finset.card_le_card (show ({u, v, w} : Finset V) ⊆ S₀ from hnone)
                omega
              -- Then t₀ has NO neighbors in Bhi, and at most |B' \ Bhi| ≤ 3 - 2 = 1 neighbor in B' \ Bhi!
              have hsub_rem : F.neighborFinset t₀ ∩ B' ⊆ B' \ Bhi := by
                intro b hb
                rcases Finset.mem_inter.mp hb with ⟨hbt0, hbB⟩
                refine Finset.mem_sdiff.mpr ⟨hbB, fun hbHi ↦ ?_⟩
                apply ht₀_notS₀
                dsimp only [S₀]
                rw [hall_same b₁ hb₁ b hbHi]
                exact Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset F b t₀).mpr ((SimpleGraph.mem_neighborFinset F t₀ b).mp hbt0).symm,
                   ht₀T⟩
              have hle1 : (F.neighborFinset t₀ ∩ B').card ≤ 1 := by
                have h1 := Finset.card_le_card hsub_rem
                have h2 := Finset.card_sdiff_add_card_eq_card (show Bhi ⊆ B' from Finset.filter_subset _ _)
                omega
              have hge2 := hall_ge2 t₀ ht₀T
              omega
            obtain ⟨ba, hba, bb, hbb, hdiff_nb⟩ := hex_diff_nb
            have hba_ne_bb : ba ≠ bb := fun h ↦ hdiff_nb (by rw [h])
            obtain ⟨x₁, y₁, hxy1, heq1⟩ := Finset.card_eq_two.mp (hBhi_all_eq2 ba hba)
            obtain ⟨x₂, y₂, hxy2, heq2⟩ := Finset.card_eq_two.mp (hBhi_all_eq2 bb hbb)
            have hne_e : s(x₁, y₁) ≠ s(x₂, y₂) := fun heq ↦ by
              apply hdiff_nb
              rw [heq1, heq2]
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · ext z; simp [or_comm]
            exact ⟨ba, hba, bb, hbb, hba_ne_bb,
              x₁, by rw [heq1]; simp, y₁, by rw [heq1]; simp,
              x₂, by rw [heq2]; simp, y₂, by rw [heq2]; simp, hxy1, hxy2, hne_e⟩
        obtain ⟨b₁, hb₁, b₂, hb₂, hb12, x₁, hx1, y₁, hy1, x₂, hx2, y₂, hy2, hxy1, hxy2, hne_e⟩ := hex_pair
        have hb1_notT : b₁ ∉ ({u, v, w} : Finset V) := fun h ↦ by
          have hb1NA : b₁ ∉ A' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₁).1).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> exact hb1NA (by assumption)
        have hb2_notT : b₂ ∉ ({u, v, w} : Finset V) := fun h ↦ by
          have hb2NA : b₂ ∉ A' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb₂).1).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl <;> exact hb2NA (by assumption)
        exact hno_two_bases hb12 hb1_notT hb2_notT
          (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy1).2 hxy1
          (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy2).2 hxy2 hne_e
          ((SimpleGraph.mem_neighborFinset F b₁ x₁).mp (Finset.mem_inter.mp hx1).1).1
          ((SimpleGraph.mem_neighborFinset F b₁ y₁).mp (Finset.mem_inter.mp hy1).1).1
          ((SimpleGraph.mem_neighborFinset F b₂ x₂).mp (Finset.mem_inter.mp hx2).1).1
          ((SimpleGraph.mem_neighborFinset F b₂ y₂).mp (Finset.mem_inter.mp hy2).1).1
      -- Move t₀ from A' to B'! Mono edges of F under A'.erase t₀ are ONLY edges from t₀ to B' (≤ 1!),
      -- plus 1 edge of T -> total ≤ 2!
      obtain ⟨t₀, ht₀T, ht₀_le1⟩ := hex_low
      let A'' : Finset V := A'.erase t₀
      have hA''_split : ¬ ((u ∈ A'' ∧ v ∈ A'' ∧ w ∈ A'') ∨ (u ∉ A'' ∧ v ∉ A'' ∧ w ∉ A'')) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht₀T
        rcases ht₀T with rfl | rfl | rfl
        · intro h; rcases h with ⟨hu, _, _⟩ | ⟨_, hv, _⟩
          · exact (Finset.mem_erase.mp hu).1 rfl
          · exact hv (Finset.mem_erase.mpr ⟨huv_ne.symm, hvA'⟩)
        · intro h; rcases h with ⟨_, hv, _⟩ | ⟨hu, _, _⟩
          · exact (Finset.mem_erase.mp hv).1 rfl
          · exact hu (Finset.mem_erase.mpr ⟨huv_ne, huA'⟩)
        · intro h; rcases h with ⟨_, _, hw⟩ | ⟨hu, _, _⟩
          · exact (Finset.mem_erase.mp hw).1 rfl
          · exact hu (Finset.mem_erase.mpr ⟨huw_ne, huA'⟩)
      have hF_A''_le1 : (F.edgeFinset \ cutEdges F A'').card ≤ 1 := by
        have hsub : F.edgeFinset \ cutEdges F A'' ⊆ (F.neighborFinset t₀ ∩ B').image (fun b ↦ s(t₀, b)) := by
          intro e he
          cases e using Sym2.ind with
          | _ a b =>
            obtain ⟨hadj, ⟨haA'', hbA''⟩ | ⟨haNA'', hbNA''⟩⟩ := (mem_monoEdges_mk_iff F A'').mp he
            · exfalso
              have hm : s(a, b) ∈ F.edgeFinset \ cutEdges F A' :=
                (mem_monoEdges_mk_iff F A').mpr ⟨hadj, Or.inl ⟨Finset.mem_of_mem_erase haA'', Finset.mem_of_mem_erase hbA''⟩⟩
              rw [hA'F] at hm; exact Finset.notMem_empty _ hm
            · by_cases haA' : a ∈ A'
              · have hat0 : a = t₀ := by
                  by_contra hne; exact haNA'' (Finset.mem_erase.mpr ⟨hne, haA'⟩)
                subst hat0
                have hbNA' : b ∉ A' := fun hbA' ↦ by
                  have hm : s(a, b) ∈ F.edgeFinset \ cutEdges F A' :=
                    (mem_monoEdges_mk_iff F A').mpr ⟨hadj, Or.inl ⟨haA', hbA'⟩⟩
                  rw [hA'F] at hm; exact Finset.notMem_empty _ hm
                exact Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset F a b).mpr hadj, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbNA'⟩⟩, rfl⟩
              · by_cases hbA' : b ∈ A'
                · have hbt0 : b = t₀ := by
                    by_contra hne; exact hbNA'' (Finset.mem_erase.mpr ⟨hne, hbA'⟩)
                  subst hbt0
                  exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset F b a).mpr hadj.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haA'⟩⟩,
                    Sym2.eq_swap⟩
                · exfalso
                  have hm : s(a, b) ∈ F.edgeFinset \ cutEdges F A' :=
                    (mem_monoEdges_mk_iff F A').mpr ⟨hadj, Or.inr ⟨haA', hbA'⟩⟩
                  rw [hA'F] at hm; exact Finset.notMem_empty _ hm
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ht₀_le1)
      exact ⟨A'', (hsplit_T_le A'' hA''_split).trans (by omega)⟩
    · -- T is already split by A: at most 0 + 1 = 1 ≤ 2 mono edges!
      exact ⟨A, (hsplit_T_le A hT_same).trans (by rw [hA_F]; simp)⟩
  · -- Case B: F is NON-BIPARTITE and triangle-free on n ≤ 6 vertices!
    push Not at hFbip
    have hV_ne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
    obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun z ↦ F.degree z) hV_ne
    set Δ : ℕ := F.degree v₀
    let A : Finset V := F.neighborFinset v₀
    let B : Finset V := Finset.univ \ A
    have hA_card : A.card = Δ := SimpleGraph.card_neighborFinset_eq_degree F v₀
    have hB_card : B.card = Fintype.card V - Δ := by
      dsimp only [B]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]
    have hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b := by
      intro a ha b hb hab
      have h1 : F.Adj v₀ a := (SimpleGraph.mem_neighborFinset F v₀ a).mp ha
      have h2 : F.Adj v₀ b := (SimpleGraph.mem_neighborFinset F v₀ b).mp hb
      apply hF_free {v₀, a, b}
      refine ⟨fun p hp q hq hpq ↦ ?_, by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [F.ne_of_adj h1, F.ne_of_adj h2, F.ne_of_adj hab]⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact h1
      · exact h2
      · exact h1.symm
      · exact (hpq rfl).elim
      · exact hab
      · exact h2.symm
      · exact hab.symm
      · exact (hpq rfl).elim
    have hv₀B : v₀ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
      F.ne_of_adj ((SimpleGraph.mem_neighborFinset F v₀ v₀).mp h) rfl⟩
    have hv₀_noB : ∀ b ∈ B, ¬ F.Adj v₀ b := fun b hb hadj ↦
      (Finset.mem_sdiff.mp hb).2 ((SimpleGraph.mem_neighborFinset F v₀ b).mpr hadj)
    -- B must contain at least one F-edge s(x, y), with x, y ∈ B.erase v₀!
    obtain ⟨e₀, he₀⟩ := hFbip A
    cases e₀ using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy_F, ⟨hxA, hyA⟩ | ⟨hxNA, hyNA⟩⟩ := (mem_monoEdges_mk_iff F A).mp he₀
      · exact (hA_indep x hxA y hyA hxy_F).elim
      · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxNA⟩
        have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNA⟩
        have hxy_ne : x ≠ y := F.ne_of_adj hxy_F
        have hxv0 : x ≠ v₀ := fun h ↦ hv₀_noB y hyB (h ▸ hxy_F)
        have hyv0 : y ≠ v₀ := fun h ↦ hv₀_noB x hxB (h ▸ hxy_F.symm)
        have hB_ge3 : 3 ≤ B.card := by
          have hsub : ({v₀, x, y} : Finset V) ⊆ B := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at this
          · exact this
          · simp [hxy_ne]
          · simp [hxv0.symm, hyv0.symm]
        -- Also Δ ≥ 2 (if Δ ≤ 1 then F is a matching, hence bipartite!)
        have hΔ_ge2 : 2 ≤ Δ := by
          by_contra hlt2
          have hΔ1 : ∀ z : V, F.degree z ≤ 1 := fun z ↦
            (hv₀_max z (Finset.mem_univ z)).trans (by omega)
          -- Any graph with Δ ≤ 1 is bipartite: pick one vertex from each edge (e.g. via Fintype.equivFin)!
          let ef : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
          let A_m : Finset V := Finset.univ.filter (fun z ↦ ∃ w, F.Adj z w ∧ ef z < ef w)
          apply (hFbip A_m).ne_empty
          ext e
          simp only [Finset.notMem_empty, iff_false]
          cases e using Sym2.ind with
          | _ a b =>
            intro hm
            obtain ⟨hab, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := (mem_monoEdges_mk_iff F A_m).mp hm
            · obtain ⟨a', haa', hlt_a⟩ := (Finset.mem_filter.mp ha).2
              obtain ⟨b', hbb', hlt_b⟩ := (Finset.mem_filter.mp hb).2
              have ha_uniq : ∀ z, F.Adj a z → z = b := fun z haz ↦ by
                have hc : (F.neighborFinset a).card ≤ 1 := by
                  rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ1 a
                by_contra hne
                have hpair : ({z, b} : Finset V) ⊆ F.neighborFinset a := fun p hp ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl
                  · exact (SimpleGraph.mem_neighborFinset F a p).mpr haz
                  · exact (SimpleGraph.mem_neighborFinset F a p).mpr hab
                have := Finset.card_le_card hpair
                rw [Finset.card_pair hne] at this; omega
              have hb_uniq : ∀ z, F.Adj b z → z = a := fun z hbz ↦ by
                have hc : (F.neighborFinset b).card ≤ 1 := by
                  rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ1 b
                by_contra hne
                have hpair : ({z, a} : Finset V) ⊆ F.neighborFinset b := fun p hp ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl
                  · exact (SimpleGraph.mem_neighborFinset F b p).mpr hbz
                  · exact (SimpleGraph.mem_neighborFinset F b p).mpr hab.symm
                have := Finset.card_le_card hpair
                rw [Finset.card_pair hne] at this; omega
              have h1 := ha_uniq a' haa'; subst h1
              have h2 := hb_uniq b' hbb'; subst h2
              omega
            · have hne : ef a ≠ ef b := fun h ↦ F.ne_of_adj hab (ef.injective h)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, hab, hlt⟩⟩)
              · exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, hab.symm, hgt⟩⟩)
        -- Since Δ ≥ 2, |B| ≥ 3, and |A| + |B| = n ≤ 6, ONLY THREE CASES:
        -- (i) n = 5, Δ = 2, |B| = 3
        -- (ii) n = 6, Δ = 3, |B| = 3
        -- (iii) n = 6, Δ = 2, |B| = 4
        have hΔ23 : Δ = 2 ∨ Δ = 3 := by omega
        rcases hΔ23 with hΔ2 | hΔ3
        · -- Δ = 2: either |B| = 3 (n = 5) or |B| = 4 (n = 6)!
          -- First show F[B] has ONLY the single edge s(x, y)!
          have hFB_single : F.edgeFinset \ cutEdges F A = {s(x, y)} := by
            ext e
            simp only [Finset.mem_singleton]
            constructor
            · intro hm
              cases e using Sym2.ind with
              | _ p q =>
                obtain ⟨hpq, ⟨hpA, hqA⟩ | ⟨hpNA, hqNA⟩⟩ := (mem_monoEdges_mk_iff F A).mp hm
                · exact (hA_indep p hpA q hqA hpq).elim
                · have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpNA⟩
                  have hqB : q ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqNA⟩
                  have hpv0 : p ≠ v₀ := fun h ↦ hv₀_noB q hqB (h ▸ hpq)
                  have hqv0 : q ≠ v₀ := fun h ↦ hv₀_noB p hpB (h ▸ hpq.symm)
                  by_contra hne_xy
                  -- If |B| = 3 then B = {v₀, x, y}, so {p, q} = {x, y}, impossible!
                  -- If |B| = 4 then B = {v₀, x, y, z}, so {p, q} shares a vertex with {x, y} (say y)
                  -- making a path x - y - z in B; since Δ = 2, middle vertex y has 0 neighbors in A,
                  -- so A' = insert y A makes F bipartite, contradicting hFbip!
                  have hB4 : B.card = 4 := by
                    by_contra hne4
                    have hB3 : B.card = 3 := by omega
                    have hBeq : B = {v₀, x, y} := Finset.eq_of_subset_of_card_le
                      (fun z hz ↦ by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl | rfl <;> assumption)
                      (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                          · omega
                          · simp [hxy_ne]
                          · simp [hxv0.symm, hyv0.symm]) |>.symm
                    rw [hBeq] at hpB hqB
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hpB hqB
                    rcases hpB with rfl | rfl | rfl <;> rcases hqB with rfl | rfl | rfl
                    · exact F.ne_of_adj hpq rfl
                    · exact hpv0 rfl
                    · exact hpv0 rfl
                    · exact hqv0 rfl
                    · exact F.ne_of_adj hpq rfl
                    · exact hne_xy rfl
                    · exact hqv0 rfl
                    · exact hne_xy Sym2.eq_swap
                    · exact F.ne_of_adj hpq rfl
                  -- |B| = 4: extract the 4th vertex z ∈ B \ {v₀, x, y}
                  have hc1 : (B \ {v₀, x, y}).card = 1 := by
                    have hsub3 : ({v₀, x, y} : Finset V) ⊆ B := fun z hz ↦ by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl | rfl <;> assumption
                    rw [Finset.card_sdiff_of_subset hsub3, Finset.card_insert_of_notMem,
                      Finset.card_insert_of_notMem, Finset.card_singleton, hB4]
                    · simp [hxy_ne]
                    · simp [hxv0.symm, hyv0.symm]
                  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
                  have hz_mem : z ∈ B \ {v₀, x, y} := by rw [hz_eq]; simp
                  have hzB : z ∈ B := (Finset.mem_sdiff.mp hz_mem).1
                  have hz_not : z ≠ v₀ ∧ z ≠ x ∧ z ≠ y := by
                    have h := (Finset.mem_sdiff.mp hz_mem).2
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
                  have hBeq4 : ∀ r ∈ B, r = v₀ ∨ r = x ∨ r = y ∨ r = z := fun r hr ↦ by
                    by_cases h : r ∈ ({v₀, x, y} : Finset V)
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                      rcases h with h | h | h
                      · exact Or.inl h
                      · exact Or.inr (Or.inl h)
                      · exact Or.inr (Or.inr (Or.inl h))
                    · have hm : r ∈ B \ {v₀, x, y} := Finset.mem_sdiff.mpr ⟨hr, h⟩
                      rw [hz_eq, Finset.mem_singleton] at hm
                      exact Or.inr (Or.inr (Or.inr hm))
                  -- Helper: if m ∈ B is adjacent in F to two distinct vertices r₁, r₂ ∈ B,
                  -- then m has degree 2 inside B, hence 0 neighbors in A, so insert m A cuts ALL of F!
                  have hkill_path : ∀ {m r₁ r₂ : V}, m ∈ B → r₁ ∈ B → r₂ ∈ B → r₁ ≠ r₂ →
                      (∀ b ∈ B, b = v₀ ∨ b = m ∨ b = r₁ ∨ b = r₂) →
                      F.Adj m r₁ → F.Adj m r₂ → False := by
                    intro m r₁ r₂ hmB hr1B hr2B hr12 hallB hmr1 hmr2
                    have hdeg_m : F.degree m ≤ 2 := (hv₀_max m (Finset.mem_univ m)).trans (by omega)
                    have hNm_eq : F.neighborFinset m = {r₁, r₂} := by
                      have hsub : ({r₁, r₂} : Finset V) ⊆ F.neighborFinset m := fun b hb ↦ by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                        rcases hb with rfl | rfl
                        · exact (SimpleGraph.mem_neighborFinset F m b).mpr hmr1
                        · exact (SimpleGraph.mem_neighborFinset F m b).mpr hmr2
                      exact (Finset.eq_of_subset_of_card_le hsub
                        (by rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hr12]; exact hdeg_m)).symm
                    have hm_noA : ∀ a ∈ A, ¬ F.Adj m a := fun a ha hadj ↦ by
                      have : a ∈ ({r₁, r₂} : Finset V) := hNm_eq ▸ (SimpleGraph.mem_neighborFinset F m a).mpr hadj
                      simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with rfl | rfl
                      · exact (Finset.mem_sdiff.mp hr1B).2 ha
                      · exact (Finset.mem_sdiff.mp hr2B).2 ha
                    have hr12_nadj : ¬ F.Adj r₁ r₂ := fun h12 ↦ by
                      apply hF_free {m, r₁, r₂}
                      refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [F.ne_of_adj hmr1, F.ne_of_adj hmr2, hr12]⟩
                      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
                      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
                      · exact (hab rfl).elim
                      · exact hmr1
                      · exact hmr2
                      · exact hmr1.symm
                      · exact (hab rfl).elim
                      · exact h12
                      · exact hmr2.symm
                      · exact h12.symm
                      · exact (hab rfl).elim
                    apply (hFbip (insert m A)).ne_empty
                    ext e'
                    simp only [Finset.notMem_empty, iff_false]
                    cases e' using Sym2.ind with
                    | _ a b =>
                      intro hmono
                      obtain ⟨hab, ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩⟩ := (mem_monoEdges_mk_iff F (insert m A)).mp hmono
                      · simp only [Finset.mem_insert] at ha1 hb1
                        rcases ha1 with rfl | haA <;> rcases hb1 with rfl | hbA
                        · exact F.ne_of_adj hab rfl
                        · exact hm_noA b hbA hab
                        · exact hm_noA a haA hab.symm
                        · exact hA_indep a haA b hbA hab
                      · simp only [Finset.mem_insert, not_or] at ha2 hb2
                        have haB : a ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha2.2⟩
                        have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb2.2⟩
                        rcases hallB a haB with rfl | h | rfl | rfl
                        · exact hv₀_noB b hbB hab
                        · exact ha2.1 h
                        · rcases hallB b hbB with rfl | h | rfl | rfl
                          · exact hv₀_noB a hr1B hab.symm
                          · exact hb2.1 h
                          · exact F.ne_of_adj hab rfl
                          · exact hr12_nadj hab
                        · rcases hallB b hbB with rfl | h | rfl | rfl
                          · exact hv₀_noB a hr2B hab.symm
                          · exact hb2.1 h
                          · exact hr12_nadj hab.symm
                          · exact F.ne_of_adj hab rfl
                  have hBeq4_xy : ∀ b ∈ B, b = v₀ ∨ b = x ∨ b = y ∨ b = z := hBeq4
                  have hBeq4_yx : ∀ b ∈ B, b = v₀ ∨ b = y ∨ b = x ∨ b = z := fun b hb ↦ by
                    rcases hBeq4 b hb with h | h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr (Or.inr h))
                  rcases hBeq4 p hpB with rfl | rfl | rfl | rfl <;> rcases hBeq4 q hqB with rfl | rfl | rfl | rfl
                  · exact F.ne_of_adj hpq rfl
                  · exact hpv0 rfl
                  · exact hpv0 rfl
                  · exact hpv0 rfl
                  · exact hqv0 rfl
                  · exact F.ne_of_adj hpq rfl
                  · exact hne_xy rfl
                  · exact hkill_path hxB hyB hzB hz_not.2.2.symm hBeq4_xy hxy_F hpq
                  · exact hqv0 rfl
                  · exact hne_xy Sym2.eq_swap
                  · exact F.ne_of_adj hpq rfl
                  · exact hkill_path hyB hxB hzB hz_not.2.1.symm hBeq4_yx hxy_F.symm hpq
                  · exact hqv0 rfl
                  · exact hkill_path hxB hyB hzB hz_not.2.2.symm hBeq4_xy hxy_F hpq.symm
                  · exact hkill_path hyB hxB hzB hz_not.2.1.symm hBeq4_yx hxy_F.symm hpq.symm
                  · exact F.ne_of_adj hpq rfl
            · rintro rfl; exact he₀
          -- Now F \ cutEdges F A = {s(x, y)} (card = 1)!
          -- If T = {u, v, w} is split by A, done (≤ 1 + 1 = 2)!
          by_cases hT_same : (u ∈ A ∧ v ∈ A ∧ w ∈ A) ∨ (u ∉ A ∧ v ∉ A ∧ w ∉ A)
          · rcases hT_same with ⟨huA, hvA, hwA⟩ | ⟨huNA, hvNA, hwNA⟩
            · -- Impossible: |A| = Δ = 2 < 3 = |{u, v, w}|!
              have hsub : ({u, v, w} : Finset V) ⊆ A := fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              have := Finset.card_le_card hsub; omega
            · -- T = {u, v, w} ⊆ B! Since s(x, y) ∈ E(F) is disjoint from ET, NOT both x and y lie in T!
              -- And since |B| ≤ 4 and |T| = 3, AT LEAST ONE of x, y lies in T (since B has ≤ 1 vertex outside T)!
              have hnot_both_xy : ¬ (x ∈ ({u, v, w} : Finset V) ∧ y ∈ ({u, v, w} : Finset V)) := by
                rintro ⟨hxT, hyT⟩
                have hnotET : s(x, y) ∉ (ET : Set (Sym2 V)) := ((SimpleGraph.deleteEdges_adj).mp hxy_F).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
                apply hnotET
                simp only [ET, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
                rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
                · exact (hxy_ne rfl).elim
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl Sym2.eq_swap
                · exact (hxy_ne rfl).elim
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl Sym2.eq_swap)
                · exact Or.inr (Or.inr Sym2.eq_swap)
                · exact (hxy_ne rfl).elim
              have hT_sub_B : ({u, v, w} : Finset V) ⊆ B := fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hz with rfl | rfl | rfl <;> assumption
              have hex_one_in_T : (x ∈ ({u, v, w} : Finset V) ∧ y ∉ ({u, v, w} : Finset V)) ∨
                  (y ∈ ({u, v, w} : Finset V) ∧ x ∉ ({u, v, w} : Finset V)) := by
                by_cases hxT : x ∈ ({u, v, w} : Finset V)
                · exact Or.inl ⟨hxT, fun hyT ↦ hnot_both_xy ⟨hxT, hyT⟩⟩
                · by_cases hyT : y ∈ ({u, v, w} : Finset V)
                  · exact Or.inr ⟨hyT, hxT⟩
                  · exfalso
                    have hsub5 : insert x (insert y ({u, v, w} : Finset V)) ⊆ B :=
                      Finset.insert_subset hxB (Finset.insert_subset hyB hT_sub_B)
                    have hc5 : (insert x (insert y ({u, v, w} : Finset V))).card = 5 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hT_card]
                      · exact hyT
                      · simp [hxy_ne, hxT]
                    have := Finset.card_le_card hsub5
                    omega
              -- Move whichever of x, y lies in T from B to A!
              -- Moving that vertex fixes s(x, y), adds ≤ 1 F-edge to A (since Δ = 2 and it has edge s(x, y) in B!),
              -- and splits T (≤ 1 edge in T) -> total ≤ 2!
              have hmove : ∀ {p q : V}, F.Adj p q → p ∈ ({u, v, w} : Finset V) → q ∉ ({u, v, w} : Finset V) →
                  F.edgeFinset \ cutEdges F A = {s(p, q)} →
                  ∃ A' : Finset V, (H.edgeFinset \ cutEdges H A').card ≤ 2 := by
                intro p q hpq hpT hqNT hFsingle
                let A' : Finset V := insert p A
                have hA'_split : ¬ ((u ∈ A' ∧ v ∈ A' ∧ w ∈ A') ∨ (u ∉ A' ∧ v ∉ A' ∧ w ∉ A')) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hpT
                  rcases hpT with rfl | rfl | rfl
                  · intro h; rcases h with ⟨_, hv, _⟩ | ⟨hu, _, _⟩
                    · simp only [A', Finset.mem_insert] at hv; rcases hv with h | h; exact huv_ne h.symm; exact hvNA h
                    · exact hu (Finset.mem_insert_self _ _)
                  · intro h; rcases h with ⟨hu, _, _⟩ | ⟨_, hv, _⟩
                    · simp only [A', Finset.mem_insert] at hu; rcases hu with h | h; exact huv_ne h; exact huNA h
                    · exact hv (Finset.mem_insert_self _ _)
                  · intro h; rcases h with ⟨hu, _, _⟩ | ⟨_, _, hw⟩
                    · simp only [A', Finset.mem_insert] at hu; rcases hu with h | h; exact huw_ne h; exact huNA h
                    · exact hw (Finset.mem_insert_self _ _)
                have hpNA : p ∉ A := fun h ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hpT
                  rcases hpT with rfl | rfl | rfl <;> contradiction
                have hqNA : q ∉ A := by
                  have h := Finset.mem_singleton_self s(p, q)
                  rw [← hFsingle] at h
                  obtain ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := (mem_monoEdges_mk_iff F A).mp h
                  · exact (hpNA h1).elim
                  · exact h2
                have hp_degA_le1 : (F.neighborFinset p ∩ A).card ≤ 1 := by
                  have hsub_Np : insert q (F.neighborFinset p ∩ A) ⊆ F.neighborFinset p :=
                    Finset.insert_subset ((SimpleGraph.mem_neighborFinset F p q).mpr hpq) Finset.inter_subset_left
                  have hq_not_in : q ∉ F.neighborFinset p ∩ A := fun h ↦ hqNA (Finset.mem_inter.mp h).2
                  have hle2 : (F.neighborFinset p).card ≤ 2 := by
                    rw [SimpleGraph.card_neighborFinset_eq_degree]
                    exact (hv₀_max p (Finset.mem_univ p)).trans (by omega)
                  have hc := Finset.card_le_card hsub_Np
                  rw [Finset.card_insert_of_notMem hq_not_in] at hc
                  omega
                have hF_A'_le1 : (F.edgeFinset \ cutEdges F A').card ≤ 1 := by
                  have hsub : F.edgeFinset \ cutEdges F A' ⊆ (F.neighborFinset p ∩ A).image (fun a ↦ s(p, a)) := by
                    intro e he
                    cases e using Sym2.ind with
                    | _ a b =>
                      obtain ⟨hab, ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩⟩ := (mem_monoEdges_mk_iff F A').mp he
                      · simp only [A', Finset.mem_insert] at ha1 hb1
                        rcases ha1 with rfl | haA <;> rcases hb1 with rfl | hbA
                        · exact (F.ne_of_adj hab rfl).elim
                        · exact Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr
                            ⟨(SimpleGraph.mem_neighborFinset F a b).mpr hab, hbA⟩, rfl⟩
                        · exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr
                            ⟨(SimpleGraph.mem_neighborFinset F b a).mpr hab.symm, haA⟩, Sym2.eq_swap⟩
                        · exact (hA_indep a haA b hbA hab).elim
                      · simp only [A', Finset.mem_insert, not_or] at ha2 hb2
                        have hm : s(a, b) ∈ F.edgeFinset \ cutEdges F A :=
                          (mem_monoEdges_mk_iff F A).mpr ⟨hab, Or.inr ⟨ha2.2, hb2.2⟩⟩
                        rw [hFsingle, Finset.mem_singleton, Sym2.eq_iff] at hm
                        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact (ha2.1 rfl).elim
                        · exact (hb2.1 rfl).elim
                  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans hp_degA_le1)
                exact ⟨A', (hsplit_T_le A' hA'_split).trans (by omega)⟩
              rcases hex_one_in_T with ⟨hxT, hyNT⟩ | ⟨hyT, hxNT⟩
              · exact hmove hxy_F hxT hyNT hFB_single
              · exact hmove hxy_F.symm hyT hxNT (by rw [hFB_single, Sym2.eq_swap])
          · exact ⟨A, (hsplit_T_le A hT_same).trans (by rw [hFB_single]; simp)⟩
        · -- Δ = 3 (hence n = 6, |A| = 3, |B| = 3, B = {v₀, x, y}, F \ cutEdges F A = {s(x, y)})!
          have hB3 : B.card = 3 := by omega
          have hBeq : B = {v₀, x, y} := (Finset.eq_of_subset_of_card_le
            (fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption)
            (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · omega
                · simp [hxy_ne]
                · simp [hxv0.symm, hyv0.symm])).symm
          have hFB_single : F.edgeFinset \ cutEdges F A = {s(x, y)} := by
            ext e
            simp only [Finset.mem_singleton]
            constructor
            · intro hm
              cases e using Sym2.ind with
              | _ p q =>
                obtain ⟨hpq, ⟨hpA, hqA⟩ | ⟨hpNA, hqNA⟩⟩ := (mem_monoEdges_mk_iff F A).mp hm
                · exact (hA_indep p hpA q hqA hpq).elim
                · have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpNA⟩
                  have hqB : q ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqNA⟩
                  rw [hBeq] at hpB hqB
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hpB hqB
                  rcases hpB with rfl | rfl | rfl <;> rcases hqB with rfl | rfl | rfl
                  · exact (F.ne_of_adj hpq rfl).elim
                  · exact (hv₀_noB q hxB hpq).elim
                  · exact (hv₀_noB q hyB hpq).elim
                  · exact (hv₀_noB p hxB hpq.symm).elim
                  · exact (F.ne_of_adj hpq rfl).elim
                  · rfl
                  · exact (hv₀_noB p hyB hpq.symm).elim
                  · exact Sym2.eq_swap
                  · exact (F.ne_of_adj hpq rfl).elim
            · rintro rfl; exact he₀
          by_cases hT_same : (u ∈ A ∧ v ∈ A ∧ w ∈ A) ∨ (u ∉ A ∧ v ∉ A ∧ w ∉ A)
          · rcases hT_same with ⟨huA, hvA, hwA⟩ | ⟨huNA, hvNA, hwNA⟩
            · -- T = A! Then v₀ is adjacent in F (hence H) to all 3 of {u, v, w},
              -- so neither x nor y can have ≥ 2 neighbors in T (else two edge-disjoint triangles with v₀!),
              -- and N_F(x) ∩ T is disjoint from N_F(y) ∩ T (since F is triangle-free and x ~ y in F!).
              have hAeqT : A = {u, v, w} := (Finset.eq_of_subset_of_card_le
                (fun z hz ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption)
                (by omega)).symm
              have hdegT_le1 : ∀ b ∈ ({x, y} : Finset V), (F.neighborFinset b ∩ {u, v, w}).card ≤ 1 := by
                intro b hb
                by_contra hge2
                obtain ⟨x₂, hx2, y₂, hy2, hxy2⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.neighborFinset b ∩ {u, v, w}).card)
                have hne_bv0 : b ≠ v₀ := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                  rcases hb with rfl | rfl <;> assumption
                have hb_notT : b ∉ ({u, v, w} : Finset V) := fun h ↦ by
                  rw [← hAeqT] at h
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                  rcases hb with rfl | rfl <;> contradiction
                have hv0_notT : v₀ ∉ ({u, v, w} : Finset V) := fun h ↦
                  (Finset.mem_sdiff.mp hv₀B).2 (hAeqT.symm ▸ h)
                -- Pick a distinct pair {x₁, y₁} in T = {u, v, w} for v₀!
                obtain ⟨z, hzT, hzx2, hzy2⟩ : ∃ z ∈ ({u, v, w} : Finset V), z ≠ x₂ ∧ z ≠ y₂ := by
                  by_contra hnone; push Not at hnone
                  have hsub : ({u, v, w} : Finset V) ⊆ {x₂, y₂} := fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact if h : z = x₂ then Or.inl h else Or.inr (hnone z hz h)
                  have := Finset.card_le_card hsub
                  rw [Finset.card_pair hxy2, hT_card] at this; omega
                have hne_pair : s(z, x₂) ≠ s(x₂, y₂) := fun heq ↦ by
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h, _⟩ | ⟨_, h⟩ <;> contradiction
                have hv0_all : ∀ t ∈ ({u, v, w} : Finset V), H.Adj v₀ t := fun t ht ↦
                  ((SimpleGraph.mem_neighborFinset F v₀ t).mp (show t ∈ A from hAeqT.symm ▸ ht)).1
                exact hno_two_bases hne_bv0.symm hv0_notT hb_notT
                  hzT (Finset.mem_inter.mp hx2).2 hzx2
                  (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy2).2 hxy2 hne_pair
                  (hv0_all z hzT) (hv0_all x₂ (Finset.mem_inter.mp hx2).2)
                  ((SimpleGraph.mem_neighborFinset F b x₂).mp (Finset.mem_inter.mp hx2).1).1
                  ((SimpleGraph.mem_neighborFinset F b y₂).mp (Finset.mem_inter.mp hy2).1).1
              have hdisj_xyT : Disjoint (F.neighborFinset x ∩ {u, v, w}) (F.neighborFinset y ∩ {u, v, w}) := by
                rw [Finset.disjoint_left]
                intro t ht1 ht2
                have hxt : F.Adj x t := (SimpleGraph.mem_neighborFinset F x t).mp (Finset.mem_inter.mp ht1).1
                have hyt : F.Adj y t := (SimpleGraph.mem_neighborFinset F y t).mp (Finset.mem_inter.mp ht2).1
                apply hF_free {x, y, t}
                refine ⟨fun p hp q hq hpq ↦ ?_, by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hxy_ne, F.ne_of_adj hxt, F.ne_of_adj hyt]⟩
                simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
                rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                · exact (hpq rfl).elim
                · exact hxy_F
                · exact hxt
                · exact hxy_F.symm
                · exact (hpq rfl).elim
                · exact hyt
                · exact hxt.symm
                · exact hyt.symm
                · exact (hpq rfl).elim
              -- Pick t_pick ∈ T = {u, v, w} such that y ≁ t_pick in F AND ∀ t ∈ T \ {t_pick}, x ≁ t in F!
              -- Why does t_pick exist?
              --  - If N_F(x) ∩ T = {t₁}: then since N_F(x) ∩ N_F(y) = ∅, y ≁ t₁, so set t_pick := t₁!
              --  - If N_F(x) ∩ T = ∅: since |N_F(y) ∩ T| ≤ 1 < 3 = |T|, pick ANY t_pick ∈ T \ N_F(y)!
              have hex_pick : ∃ t_pick ∈ ({u, v, w} : Finset V),
                  ¬ F.Adj y t_pick ∧ ∀ t ∈ ({u, v, w} : Finset V), t ≠ t_pick → ¬ F.Adj x t := by
                by_cases hxne : (F.neighborFinset x ∩ {u, v, w}).Nonempty
                · have hc1 : (F.neighborFinset x ∩ {u, v, w}).card = 1 := by
                    have hle := hdegT_le1 x (by simp)
                    have hpos := hxne.card_pos
                    omega
                  obtain ⟨t1, ht1_eq⟩ := Finset.card_eq_one.mp hc1
                  have ht1_in : t1 ∈ F.neighborFinset x ∩ {u, v, w} := by rw [ht1_eq]; simp
                  refine ⟨t1, (Finset.mem_inter.mp ht1_in).2, ?_, ?_⟩
                  · intro hyt1
                    exact Finset.disjoint_left.mp hdisj_xyT ht1_in
                      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset F y t1).mpr hyt1,
                        (Finset.mem_inter.mp ht1_in).2⟩)
                  · intro t htT hne hxt
                    have hmem : t ∈ F.neighborFinset x ∩ {u, v, w} :=
                      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset F x t).mpr hxt, htT⟩
                    rw [ht1_eq, Finset.mem_singleton] at hmem
                    exact hne hmem
                · have hxe : F.neighborFinset x ∩ {u, v, w} = ∅ := Finset.not_nonempty_iff_eq_empty.mp hxne
                  obtain ⟨t1, ht1T, ht1_noty⟩ : ∃ t1 ∈ ({u, v, w} : Finset V), t1 ∉ F.neighborFinset y ∩ {u, v, w} := by
                    by_contra hnone; push Not at hnone
                    have h1 := Finset.card_le_card (show ({u, v, w} : Finset V) ⊆ F.neighborFinset y ∩ {u, v, w} from hnone)
                    have h2 := hdegT_le1 y (by simp)
                    omega
                  refine ⟨t1, ht1T, fun hyt1 ↦ ht1_noty (Finset.mem_inter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset F y t1).mpr hyt1, ht1T⟩), ?_⟩
                  intro t htT _ hxt
                  have hm : t ∈ F.neighborFinset x ∩ {u, v, w} :=
                    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset F x t).mpr hxt, htT⟩
                  rw [hxe] at hm; exact Finset.notMem_empty _ hm
              obtain ⟨t_pick, ht_pickT, hy_npick, hx_nother⟩ := hex_pick
              -- Set A* := {v₀, t_pick, y}!
              -- In F: inside A* ONLY s(v₀, t_pick) (since v₀ ≁ y and y ≁ t_pick!);
              --       outside A* = (T \ {t_pick}) ∪ {x}: NO F-edges at all (T = A is F-indep, and x ≁ T \ {t_pick}!)!
              -- Plus T is split ({t_pick} vs T \ {t_pick}) -> at most 1 + 1 = 2 mono edges in H!!
              let Astar : Finset V := {v₀, t_pick, y}
              have hAstar_split : ¬ ((u ∈ Astar ∧ v ∈ Astar ∧ w ∈ Astar) ∨ (u ∉ Astar ∧ v ∉ Astar ∧ w ∉ Astar)) := by
                have hv0_notT : v₀ ∉ ({u, v, w} : Finset V) := fun h ↦
                  (Finset.mem_sdiff.mp hv₀B).2 (hAeqT.symm ▸ h)
                have hy_notT : y ∉ ({u, v, w} : Finset V) := fun h ↦ hyNA (hAeqT.symm ▸ h)
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht_pickT
                rcases ht_pickT with rfl | rfl | rfl
                · intro h; rcases h with ⟨_, hv, _⟩ | ⟨hu, _, _⟩
                  · simp only [Astar, Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | h | rfl
                    · exact hv0_notT (by simp)
                    · exact huv_ne h.symm
                    · exact hy_notT (by simp)
                  · exact hu (by simp [Astar])
                · intro h; rcases h with ⟨hu, _, _⟩ | ⟨_, hv, _⟩
                  · simp only [Astar, Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | h | rfl
                    · exact hv0_notT (by simp)
                    · exact huv_ne h
                    · exact hy_notT (by simp)
                  · exact hv (by simp [Astar])
                · intro h; rcases h with ⟨hu, _, _⟩ | ⟨_, _, hw⟩
                  · simp only [Astar, Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | h | rfl
                    · exact hv0_notT (by simp)
                    · exact huw_ne h
                    · exact hy_notT (by simp)
                  · exact hw (by simp [Astar])
              have hF_Astar_le1 : (F.edgeFinset \ cutEdges F Astar).card ≤ 1 := by
                have hsub : F.edgeFinset \ cutEdges F Astar ⊆ {s(v₀, t_pick)} := by
                  intro e he
                  cases e using Sym2.ind with
                  | _ a b =>
                    obtain ⟨hab, ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩⟩ := (mem_monoEdges_mk_iff F Astar).mp he
                    · simp only [Astar, Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
                      rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl
                      · exact (F.ne_of_adj hab rfl).elim
                      · exact Finset.mem_singleton_self _
                      · exact (hv₀_noB b hyB hab).elim
                      · exact Finset.mem_singleton.mpr Sym2.eq_swap
                      · exact (F.ne_of_adj hab rfl).elim
                      · exact (hy_npick hab.symm).elim
                      · exact (hv₀_noB a hyB hab.symm).elim
                      · exact (hy_npick hab).elim
                      · exact (F.ne_of_adj hab rfl).elim
                    · exfalso
                      -- Every vertex outside Astar is either x or in T \ {t_pick} (all F-independent!)
                      have hmem_out : ∀ r : V, r ∉ Astar → r = x ∨ (r ∈ ({u, v, w} : Finset V) ∧ r ≠ t_pick) := by
                        intro r hr
                        by_cases hrA : r ∈ A
                        · rw [hAeqT] at hrA
                          exact Or.inr ⟨hrA, fun h ↦ hr (by simp [Astar, h])⟩
                        · have hrB : r ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrA⟩
                          rw [hBeq] at hrB
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hrB
                          rcases hrB with rfl | rfl | rfl
                          · exact (hr (by simp [Astar])).elim
                          · exact Or.inl rfl
                          · exact (hr (by simp [Astar])).elim
                      rcases hmem_out a ha2 with rfl | ⟨haT, ha_np⟩ <;>
                      rcases hmem_out b hb2 with rfl | ⟨hbT, hb_np⟩
                      · exact F.ne_of_adj hab rfl
                      · exact hx_nother b hbT hb_np hab
                      · exact hx_nother a haT ha_np hab.symm
                      · exact hA_indep a (hAeqT.symm ▸ haT) b (hAeqT.symm ▸ hbT) hab
                exact (Finset.card_le_card hsub).trans (by simp)
              exact ⟨Astar, (hsplit_T_le Astar hAstar_split).trans (by omega)⟩
            · -- Impossible: T ⊆ B = {v₀, x, y} means {u, v, w} = {v₀, x, y}, contradicting s(x, y) ∈ E(F) (disjoint from ET)!
              have hT_sub_B : ({u, v, w} : Finset V) ⊆ B := fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hz with rfl | rfl | rfl <;> assumption
              have hTeqB : ({u, v, w} : Finset V) = B :=
                Finset.eq_of_subset_of_card_le hT_sub_B (by omega)
              have hxT : x ∈ ({u, v, w} : Finset V) := hTeqB.symm ▸ hxB
              have hyT : y ∈ ({u, v, w} : Finset V) := hTeqB.symm ▸ hyB
              exfalso
              have hnotET : s(x, y) ∉ (ET : Set (Sym2 V)) := ((SimpleGraph.deleteEdges_adj).mp hxy_F).2
              apply hnotET
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
              simp only [ET, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
              rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
              · exact (hxy_ne rfl).elim
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl Sym2.eq_swap
              · exact (hxy_ne rfl).elim
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl Sym2.eq_swap)
              · exact Or.inr (Or.inr Sym2.eq_swap)
              · exact (hxy_ne rfl).elim
          · exact ⟨A, (hsplit_T_le A hT_same).trans (by rw [hFB_single]; simp)⟩

/-- Every simple graph `H` on at most 6 vertices with
`2 * H.edgeFinset.card > (Fintype.card V).choose 2` satisfies `SatisfiesDBTL H`
(`τ_bip(H) ≤ 2 ν_3(H)`). Structural proof, no enumeration. -/
theorem dbtl_of_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : Fintype.card V ≤ 6)
    (hdense : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card) :
    SatisfiesDBTL H := by
  classical
  -- Step 1: If H is triangle-free, dbtl_of_nu_zero closes immediately!
  by_cases hfree : H.CliqueFree 3
  · exact dbtl_of_nu_zero H hfree hdense
  · -- H has at least one triangle!
    have hex_tri : ∃ t : Finset V, H.IsNClique 3 t := by
      by_contra hnone; push Not at hnone; exact hfree (fun t ht ↦ hnone t ht)
    obtain ⟨t₀, ht₀⟩ := hex_tri
    obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩ := Finset.card_eq_three.mp ht₀.card_eq
    have huv : H.Adj u v := ht₀.isClique (by simp) (by simp) huv_ne
    have huw : H.Adj u w := ht₀.isClique (by simp) (by simp) huw_ne
    have hvw : H.Adj v w := ht₀.isClique (by simp) (by simp) hvw_ne
    have hpack1 : IsTrianglePacking H {{u, v, w}} := ⟨fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; exact ht₀, by simp⟩
    -- Step 2: Check whether H has a 2-packing!
    by_cases hhas2 : ∃ P : Finset (Finset V), IsTrianglePacking H P ∧ 2 ≤ P.card
    · -- Has ν_3(H) ≥ 2!
      -- If |V| ≤ 5: balanced cut gives τ_bip ≤ 4 ≤ 2 * 2 ≤ 2 * P.card!
      by_cases hn5 : Fintype.card V ≤ 5
      · obtain ⟨P, hP, hP2⟩ := hhas2
        obtain ⟨A, hA⟩ := exists_cut_mono_le_balanced H (Fintype.card V / 2) (Nat.div_le_self _ 2)
        have hle4 : (Fintype.card V / 2).choose 2 + (Fintype.card V - Fintype.card V / 2).choose 2 ≤ 4 := by
          have : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 ∨
              Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
          rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
        exact ⟨A, P, hP, by omega⟩
      · -- |V| = 6!
        have h6 : Fintype.card V = 6 := by omega
        by_cases hm13 : 13 ≤ H.edgeFinset.card
        · -- ≥ 13 edges -> 3-packing, and (3,3) cut gives τ_bip ≤ 6 = 2 * 3!
          obtain ⟨P3, hP3, hP3_card⟩ := exists_three_packing_of_six_ge_thirteen H h6 hm13
          obtain ⟨A, hA⟩ := exists_cut_mono_le_balanced H 3 (by omega)
          rw [h6] at hA
          exact ⟨A, P3, hP3, by rw [hP3_card]; exact hA.trans (by decide)⟩
        · -- ≤ 12 edges -> (3,3) averaging gives 5 * τ_bip ≤ 2 * 12 = 24 ⇒ τ_bip ≤ 4 ≤ 2 * 2!
          obtain ⟨P, hP, hP2⟩ := hhas2
          obtain ⟨A, hA⟩ := exists_cut_five_mul_mono_le_two_mul_edges_six H h6
          exact ⟨A, P, hP, by omega⟩
    · -- ν_3(H) = 1 (no 2-packing)! Unified structural lemma gives τ_bip(H) ≤ 2 = 2 * 1!
      have hno2 : ∀ P : Finset (Finset V), IsTrianglePacking H P → P.card ≤ 1 := fun P hP ↦ by
        by_contra hgt; exact hhas2 ⟨P, hP, by omega⟩
      obtain ⟨A, hA⟩ := exists_cut_mono_le_two_of_no_two_packing_le_six H hn hno2 huv huw hvw
      exact ⟨A, {{u, v, w}}, hpack1, by simpa using hA⟩

/-! ### Part 5: split-graph Tuza for `|K| ≤ 6` (`erdos_167_split_card_le_six`) -/

/-- Tuza's inequality `τ_3(G) ≤ 2 ν_3(G)` for every finite split graph `G` whose clique part `K`
has at most 6 vertices, with an independent set `Kᶜ` of any size and any neighbourhoods. -/
theorem erdos_167_split_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V) (hK_card : K.card ≤ 6)
    (hK_clique : G.IsClique (K : Set V))
    (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (k : ℕ) (hk : ∀ T, IsTrianglePacking G T → T.card ≤ k) :
    CanBeMadeTriangleFree G (2 * k) :=
  split_graph_tuza_of_dbtl G K hK_clique hI_indep
    (fun H _ hdense ↦ dbtl_of_card_le_six H (by rw [Fintype.card_coe]; exact hK_card)
      (by rw [Fintype.card_coe]; exact hdense))
    k hk

end SplitTuza
end Erdos167
