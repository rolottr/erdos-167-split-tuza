import Mathlib

/-!
# Blind Specification for Erdős Problem #167 (Tuza's Conjecture: `τ_3(G) ≤ 2 ν_3(G)`)

Pure-Mathlib (`v4.34.1`, pure kernel, standard axioms only) standalone specification mirroring
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/167.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`) verbatim:

- `SimpleGraph.IsTrianglePacking`: a family `T : Finset (Finset V)` of edge-disjoint triangles
  (`3`-cliques pairwise sharing at most one vertex).
- `SimpleGraph.CanBeMadeTriangleFree`: `G` can be made triangle-free by deleting at most `m` edges.
- `Erdos167.erdos_167_stmt`: verbatim statement of Tuza's conjecture (`Erdos167.erdos_167`).
- `Erdos167.erdos_167_fin_stmt`, `Erdos167.erdos_167_nu_le_stmt`, `Erdos167.IsSplitGraph`,
  `Erdos167.erdos_167_split_stmt`: standard finite, fixed-`ν_3`, and split-graph specializations.
- `Erdos167.trianglePackingNumber` (`ν_3(G)`) and `Erdos167.triangleTransversalNumber` (`τ_3(G)`).

Also proves pure-kernel structural lemmas and textbook theorems:
1. Monotonicity (`canBeMadeTriangleFree_mono_m`, `canBeMadeTriangleFree_anti_graph`,
   `isTrianglePacking_mono_graph`, `canBeMadeTriangleFree_zero_iff_cliqueFree_three`).
2. Trivial packing lower bound (`trianglePackingNumber_le_triangleTransversalNumber`: `ν_3(G) ≤ τ_3(G)`).
3. Trivial `3k` upper bound (`erdos_167_three_mul` and `triangleTransversalNumber_le_three_mul`:
   `τ_3(G) ≤ 3 ν_3(G)`).
4. Equivalence between quantifier form `erdos_167_stmt` and extremal form `τ_3(G) ≤ 2 ν_3(G)`.
5. Exact sharpness witness on `K_4` (`erdos_167_K4`, `trianglePackingNumber_top_four = 1`,
   `triangleTransversalNumber_top_four = 2`).

*References:*
- [erdosproblems.com/167](https://www.erdosproblems.com/167)
- [Er88] P. Erdős, *Problems and results in combinatorial analysis and graph theory*,
  Discrete Math. (1988), 81–92.
- [Ha99] P. E. Haxell, *Packing and covering triangles in graphs*, Discrete Math. (1999), 251–254.
-/

namespace SimpleGraph

variable {V : Type*}

/-- `T` is a family of edge-disjoint triangles in `G`: every member is a `3`-clique of `G`, and
two distinct members share at most one vertex.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`. -/
def IsTrianglePacking [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧ (T : Set (Finset V)).Pairwise (fun s t ↦ (s ∩ t).card ≤ 1)

/-- `G` can be made triangle-free by deleting at most `m` of its edges.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`. -/
def CanBeMadeTriangleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card ≤ m ∧
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

end SimpleGraph

namespace Erdos167

open SimpleGraph

/-- Verbatim statement of Tuza's conjecture (`Erdos167.erdos_167`). -/
def erdos_167_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)

/-- Finite `Fin n` specialization of Erdős Problem #167. -/
def erdos_167_fin_stmt : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)

/-- Fixed packing-number specialization (`ν_3(G) ≤ k`) of Tuza's conjecture. -/
def erdos_167_nu_le_stmt (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)

/-- Split-graph predicate: `V` partitions into a clique `K` and an independent set `Kᶜ`. -/
def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ

/-- Open split-graph specialization of Tuza's conjecture. -/
def erdos_167_split_stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    IsSplitGraph G →
    (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)

/-- Maximum number `ν_3(G)` of pairwise edge-disjoint triangles in `G`. -/
noncomputable def trianglePackingNumber {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Finset V), IsTrianglePacking G T ∧ T.card = k}

/-- Minimum number `τ_3(G)` of edges whose deletion makes `G` triangle-free. -/
noncomputable def triangleTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | CanBeMadeTriangleFree G m}

/-! ### Basic Monotonicity and Structural Lemmas -/

theorem isTrianglePacking_empty {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsTrianglePacking G ∅ := by
  simp [IsTrianglePacking]

theorem canBeMadeTriangleFree_mono {V : Type*} {G : SimpleGraph V} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (h : CanBeMadeTriangleFree G m₁) : CanBeMadeTriangleFree G m₂ := by
  obtain ⟨S, hSsub, hScard, hfree⟩ := h
  exact ⟨S, hSsub, hScard.trans hm, hfree⟩

theorem canBeMadeTriangleFree_mono_m {V : Type*} {G : SimpleGraph V} {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (h : CanBeMadeTriangleFree G m₁) : CanBeMadeTriangleFree G m₂ :=
  canBeMadeTriangleFree_mono hle h

theorem erdos_167_fin_of_stmt (h : erdos_167_stmt) : erdos_167_fin_stmt :=
  fun n G k hk ↦ h (Fin n) G k hk

theorem erdos_167_nu_le_of_stmt (k : ℕ) (h : erdos_167_stmt) : erdos_167_nu_le_stmt k :=
  fun V _ _ G hk ↦ h V G k hk

theorem erdos_167_split_of_stmt (h : erdos_167_stmt) : erdos_167_split_stmt :=
  fun V _ _ G k _ hk ↦ h V G k hk

theorem canBeMadeTriangleFree_zero_iff_cliqueFree_three {V : Type*} (G : SimpleGraph V) :
    CanBeMadeTriangleFree G 0 ↔ G.CliqueFree 3 := by
  constructor
  · rintro ⟨S, _, hS0, hfree⟩
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)
    subst hSe
    simpa using hfree
  · intro hfree
    refine ⟨∅, by simp, le_rfl, ?_⟩
    simpa using hfree

theorem isTrianglePacking_mono_graph {V : Type*} [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) {T : Finset (Finset V)} (hT : IsTrianglePacking G₁ T) :
    IsTrianglePacking G₂ T :=
  ⟨fun t ht ↦ (hT.1 t ht).mono hle, hT.2⟩

theorem canBeMadeTriangleFree_anti_graph {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) {m : ℕ} (h : CanBeMadeTriangleFree G₂ m) :
    CanBeMadeTriangleFree G₁ m := by
  classical
  obtain ⟨S, _, hScard, hfree⟩ := h
  let S₁ : Finset (Sym2 V) := S.filter (fun e ↦ e ∈ G₁.edgeSet)
  refine ⟨S₁, fun e he ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2,
    (Finset.card_filter_le _ _).trans hScard, ?_⟩
  intro s hs
  apply hfree s
  refine ⟨fun u hu v hv huv ↦ ?_, hs.card_eq⟩
  have hadj := hs.isClique hu hv huv
  rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
  refine ⟨hle hadj.1, fun hmem ↦ hadj.2 ?_⟩
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, hadj.1⟩)

theorem trianglePacking_set_nonempty {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    {k : ℕ | ∃ T : Finset (Finset V), IsTrianglePacking G T ∧ T.card = k}.Nonempty :=
  ⟨0, ∅, by simp [IsTrianglePacking], rfl⟩

theorem trianglePacking_set_bddAbove {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ T : Finset (Finset V), IsTrianglePacking G T ∧ T.card = k} := by
  refine ⟨(Finset.univ : Finset (Finset V)).card, ?_⟩
  rintro k ⟨T, _, rfl⟩
  exact Finset.card_le_univ T

theorem card_le_trianglePackingNumber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {T : Finset (Finset V)} (hT : IsTrianglePacking G T) :
    T.card ≤ trianglePackingNumber G :=
  le_csSup (trianglePacking_set_bddAbove G) ⟨T, hT, rfl⟩

theorem exists_max_trianglePacking {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ T : Finset (Finset V), IsTrianglePacking G T ∧ T.card = trianglePackingNumber G :=
  Nat.sSup_mem (trianglePacking_set_nonempty G) (trianglePacking_set_bddAbove G)

/-! ### Textbook `3k` Bound, `ν_3 ≤ τ_3` Lower Bound, and `K_4` Sharpness -/

/-- Textbook `3k` upper bound (`erdos_167.variants.three_mul`): deleting all edges of a maximum
triangle packing destroys every triangle using at most `3 * k` edges. -/
theorem erdos_167_three_mul {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (hk : ∀ T, IsTrianglePacking G T → T.card ≤ k) : CanBeMadeTriangleFree G (3 * k) := by
  classical
  obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking G
  let S : Finset (Sym2 V) := T.biUnion fun t ↦ t.offDiag.image Sym2.mk.uncurry
  refine ⟨S, fun e he ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    exact (hT.1 t ht).isClique ha hb hne
  · calc
      S.card ≤ ∑ t ∈ T, (t.offDiag.image Sym2.mk.uncurry).card := Finset.card_biUnion_le
      _ = ∑ _t ∈ T, 3 := Finset.sum_congr rfl fun t ht ↦ by
        rw [Sym2.card_image_offDiag, (hT.1 t ht).card_eq]; rfl
      _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * k := Nat.mul_le_mul_left 3 (hk T hT)
  · have hsG : G.IsNClique 3 s := hs.mono (G.deleteEdges_le _)
    have hst : ∀ t ∈ T, (s ∩ t).card ≤ 1 := by
      intro t ht
      by_contra hlt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ t).card)
      rw [Finset.mem_inter] at ha hb
      have hadj := hs.isClique ha.1 hb.1 hab
      rw [SimpleGraph.deleteEdges_adj] at hadj
      exact hadj.2 (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha.2, hb.2, hab⟩, rfl⟩⟩))
    have hsT : s ∉ T := fun h ↦ by
      have hle := hst s h
      rw [Finset.inter_self, hsG.card_eq] at hle
      omega
    have hpack : IsTrianglePacking G (insert s T) := by
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp ht with rfl | ht
        exacts [hsG, hT.1 t ht]
      · rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hT.2, fun t ht _ ↦ ⟨hst t ht, by rw [Finset.inter_comm]; exact hst t ht⟩⟩
    have hle := card_le_trianglePackingNumber hpack
    rw [Finset.card_insert_of_notMem hsT, hTcard] at hle
    omega

theorem triangleTransversal_set_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : {m : ℕ | CanBeMadeTriangleFree G m}.Nonempty :=
  ⟨3 * trianglePackingNumber G, erdos_167_three_mul G _ (fun _ hT ↦ card_le_trianglePackingNumber hT)⟩

theorem triangleTransversalNumber_le_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : triangleTransversalNumber G ≤ 3 * trianglePackingNumber G :=
  Nat.sInf_le (erdos_167_three_mul G _ (fun _ hT ↦ card_le_trianglePackingNumber hT))

/-- Packing lower bound `ν_3(G) ≤ τ_3(G)`: any edge-deletion set making `G` triangle-free must
contain at least one edge from each triangle in any edge-disjoint packing `T`. -/
theorem card_le_of_isTrianglePacking_and_transversal {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {T : Finset (Finset V)} (hT : IsTrianglePacking G T)
    {m : ℕ} (hm : CanBeMadeTriangleFree G m) : T.card ≤ m := by
  classical
  obtain ⟨S, hSsub, hScard, hfree⟩ := hm
  have hex : ∀ t ∈ T, ∃ e ∈ S, ∀ x ∈ e, x ∈ t := by
    intro t ht
    by_contra hnone
    push Not at hnone
    apply hfree t
    refine ⟨fun u hu v hv huv ↦ ?_, (hT.1 t ht).card_eq⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨(hT.1 t ht).isClique hu hv huv, fun hmem ↦ ?_⟩
    obtain ⟨x, hx_e, hx_not⟩ := hnone s(u, v) (Finset.mem_coe.mp hmem)
    rw [Sym2.mem_iff] at hx_e
    rcases hx_e with rfl | rfl
    · exact hx_not hu
    · exact hx_not hv
  choose f hfS hft using hex
  let g : {t // t ∈ T} → Sym2 V := fun t ↦ f t.1 t.2
  have hginj : Function.Injective g := by
    intro t₁ t₂ heq
    by_contra hne
    have hne_val : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
    have hinter := hT.2 (Finset.mem_coe.mpr t₁.2) (Finset.mem_coe.mpr t₂.2) hne_val
    have heS : f t₁.1 t₁.2 ∈ S := hfS t₁.1 t₁.2
    have heG : f t₁.1 t₁.2 ∈ G.edgeSet := hSsub (Finset.mem_coe.mpr heS)
    cases he_eq : f t₁.1 t₁.2 using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        rw [he_eq] at heG
        exact G.ne_of_adj heG
      have ha1 : a ∈ t₁.1 := hft t₁.1 t₁.2 a (by rw [he_eq]; simp)
      have hb1 : b ∈ t₁.1 := hft t₁.1 t₁.2 b (by rw [he_eq]; simp)
      have h2_eq : f t₂.1 t₂.2 = s(a, b) := heq.symm.trans he_eq
      have ha2 : a ∈ t₂.1 := hft t₂.1 t₂.2 a (by rw [h2_eq]; simp)
      have hb2 : b ∈ t₂.1 := hft t₂.1 t₂.2 b (by rw [h2_eq]; simp)
      have hpair_sub : ({a, b} : Finset V) ⊆ t₁.1 ∩ t₂.1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨ha1, ha2⟩
        · exact Finset.mem_inter.mpr ⟨hb1, hb2⟩
      have hge2 : 2 ≤ (t₁.1 ∩ t₂.1).card := by
        have hp := Finset.card_pair hab
        exact hp ▸ Finset.card_le_card hpair_sub
      omega
  have hmaps : ∀ t ∈ T.attach, g t ∈ S := fun t _ ↦ hfS t.1 t.2
  have hle_S : T.card ≤ S.card := by
    have := Finset.card_le_card_of_injOn g hmaps (fun a _ b _ h ↦ hginj h)
    simpa using this
  exact hle_S.trans hScard

/-- Fundamental packing-covering inequality: `ν_3(G) ≤ τ_3(G)` for every finite graph `G`. -/
theorem trianglePackingNumber_le_triangleTransversalNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : trianglePackingNumber G ≤ triangleTransversalNumber G := by
  obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking G
  have hmem : CanBeMadeTriangleFree G (triangleTransversalNumber G) :=
    Nat.sInf_mem (triangleTransversal_set_nonempty G)
  rw [← hTcard]
  exact card_le_of_isTrianglePacking_and_transversal hT hmem

/-- Equivalence between `erdos_167_stmt` and the extremal inequality `τ_3(G) ≤ 2 ν_3(G)`. -/
theorem erdos_167_stmt_iff_transversal_le_two_mul_packing :
    erdos_167_stmt ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        triangleTransversalNumber G ≤ 2 * trianglePackingNumber G := by
  constructor
  · intro h V _ _ G
    exact Nat.sInf_le (h V G (trianglePackingNumber G) (fun _ hT ↦ card_le_trianglePackingNumber hT))
  · intro h V _ _ G k hk
    have hν : trianglePackingNumber G ≤ k := by
      obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking G
      rw [← hTcard]
      exact hk T hT
    have hτ : triangleTransversalNumber G ≤ 2 * k := (h V G).trans (Nat.mul_le_mul_left 2 hν)
    exact canBeMadeTriangleFree_mono_m hτ (Nat.sInf_mem (triangleTransversal_set_nonempty G))

/-- Sharpness example `K_4` (`erdos_167.variants.K4`): every triangle packing of `K_4` has size at
most `1`, yet `K_4` cannot be made triangle-free by deleting at most `1` edge. -/
theorem erdos_167_K4 :
    (∀ T, IsTrianglePacking (⊤ : SimpleGraph (Fin 4)) T → T.card ≤ 1) ∧
      ¬ CanBeMadeTriangleFree (⊤ : SimpleGraph (Fin 4)) 1 := by
  refine ⟨fun T hT ↦ Finset.card_le_one.mpr fun s hs t ht ↦ ?_, ?_⟩
  · by_contra hne
    have h := hT.2 (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht) hne
    have h4 : (s ∪ t).card ≤ 4 := by simpa using Finset.card_le_univ (s ∪ t)
    have hiu := Finset.card_inter_add_card_union s t
    rw [(hT.1 s hs).card_eq, (hT.1 t ht).card_eq] at hiu
    omega
  · rintro ⟨S, _, hS, hfree⟩
    obtain ⟨e, he⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
    induction e using Sym2.ind with
    | _ a b =>
      refine hfree (Finset.univ.erase a) ⟨fun x hx y hy hxy ↦ ?_, by simp⟩
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hxy, fun hmem ↦ ?_⟩
      have heq := Finset.mem_singleton.mp (he (Finset.mem_coe.mp hmem))
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact (Finset.mem_erase.mp hx).1 rfl
      · exact (Finset.mem_erase.mp hy).1 rfl

/-- Alias preserving original spec name `erdos_167_K4_tight`. -/
theorem erdos_167_K4_tight :
    (∀ T, IsTrianglePacking (⊤ : SimpleGraph (Fin 4)) T → T.card ≤ 1) ∧
      ¬ CanBeMadeTriangleFree (⊤ : SimpleGraph (Fin 4)) 1 :=
  erdos_167_K4

/-- Exact packing number of `K_4`: `ν_3(K_4) = 1`. -/
theorem trianglePackingNumber_top_four :
    trianglePackingNumber (⊤ : SimpleGraph (Fin 4)) = 1 := by
  apply le_antisymm
  · obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking (⊤ : SimpleGraph (Fin 4))
    rw [← hTcard]
    exact erdos_167_K4.1 T hT
  · let t0 : Finset (Fin 4) := {0, 1, 2}
    have ht0 : IsTrianglePacking (⊤ : SimpleGraph (Fin 4)) {t0} := by
      refine ⟨fun t ht ↦ ?_, by simp⟩
      rw [Finset.mem_singleton.mp ht]
      exact ⟨fun x _ y _ hxy ↦ hxy, by decide⟩
    have hle := card_le_trianglePackingNumber ht0
    simpa using hle

/-- Exact transversal number of `K_4`: `τ_3(K_4) = 2` (tight for Tuza's `2 ν_3` bound). -/
theorem triangleTransversalNumber_top_four :
    triangleTransversalNumber (⊤ : SimpleGraph (Fin 4)) = 2 := by
  have hge2 : 2 ≤ triangleTransversalNumber (⊤ : SimpleGraph (Fin 4)) := by
    by_contra hlt
    have hle1 : triangleTransversalNumber (⊤ : SimpleGraph (Fin 4)) ≤ 1 := by omega
    exact erdos_167_K4.2
      (canBeMadeTriangleFree_mono_m hle1
        (Nat.sInf_mem (triangleTransversal_set_nonempty (⊤ : SimpleGraph (Fin 4)))))
  have hle2 : triangleTransversalNumber (⊤ : SimpleGraph (Fin 4)) ≤ 2 := by
    let S2 : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), (1 : Fin 4)), s((2 : Fin 4), (3 : Fin 4))}
    refine Nat.sInf_le ⟨S2, ?_, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
    · intro e he
      simp only [S2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> simp
    · intro s hs
      have hcard3 : s.card = 3 := hs.card_eq
      -- Deleting a matching {01, 23} from K_4 leaves C_4 (bipartite, triangle-free):
      -- any 3-subset of Fin 4 contains either {0, 1} or {2, 3}.
      have h01_or_23 : ((0 : Fin 4) ∈ s ∧ (1 : Fin 4) ∈ s) ∨ ((2 : Fin 4) ∈ s ∧ (3 : Fin 4) ∈ s) := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h01, h23⟩
        have hsub : s ⊆ Finset.univ := Finset.subset_univ s
        have hsum : s.card = (s ∩ {0, 1}).card + (s ∩ {2, 3}).card := by
          have hun : (s ∩ ({0, 1} : Finset (Fin 4))) ∪ (s ∩ {2, 3}) = s := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            fin_cases x <;> tauto
          have hdisj : Disjoint (s ∩ ({0, 1} : Finset (Fin 4))) (s ∩ {2, 3}) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have h1 := (Finset.mem_inter.mp hx1).2
            have h2 := (Finset.mem_inter.mp hx2).2
            fin_cases x <;> simp_all
          have hcard_un := congrArg Finset.card hun
          rw [Finset.card_union_of_disjoint hdisj] at hcard_un
          exact hcard_un.symm
        have hle1a : (s ∩ ({0, 1} : Finset (Fin 4))).card ≤ 1 := by
          by_contra hgt
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ ({0, 1} : Finset (Fin 4))).card)
          have hu' := Finset.mem_inter.mp hu
          have hv' := Finset.mem_inter.mp hv
          fin_cases u <;> fin_cases v <;> simp_all
        have hle1b : (s ∩ ({2, 3} : Finset (Fin 4))).card ≤ 1 := by
          by_contra hgt
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ ({2, 3} : Finset (Fin 4))).card)
          have hu' := Finset.mem_inter.mp hu
          have hv' := Finset.mem_inter.mp hv
          fin_cases u <;> fin_cases v <;> simp_all
        omega
      rcases h01_or_23 with ⟨h0, h1⟩ | ⟨h2, h3⟩
      · have hadj := hs.isClique h0 h1 (by decide)
        rw [SimpleGraph.deleteEdges_adj] at hadj
        exact hadj.2 (by simp [S2])
      · have hadj := hs.isClique h2 h3 (by decide)
        rw [SimpleGraph.deleteEdges_adj] at hadj
        exact hadj.2 (by simp [S2])
  omega

end Erdos167
