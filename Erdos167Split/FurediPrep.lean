import Mathlib

/-!
# Supporting lemmas: stability of triangle-free graphs and fractional bounds

Imported by `Erdos167Split/CardSeven.lean`. Its main contents:

* `furedi_stability_triangle_free`: a triangle-free graph `F` on `n` vertices has a bipartition
  `A` with `|E(F)| + |mono(A)| ≤ n^2 / 4`, where `mono(A)` is the set of edges with both ends on
  the same side.
* A version of this bound for an arbitrary graph and a triangle transversal `S`.
* `exists_cut_two_mul_mono_le_edges`: every graph has a bipartition with at most half of its edges
  monochromatic.
* Edge bounds involving fractional triangle covers.

The definitions `IsTrianglePacking`, `CanBeMadeTriangleFree` and `IsSplitGraph` of this namespace
have the same bodies as the corresponding definitions in `Erdos167Split/Definitions.lean`.

These declarations are kernel-checked as part of the build, but only the declarations listed in
`Audit.lean` are claims of this repository.

Provenance: `experiments/shared_specs/Erdos167FurediPrep.lean` of the development repository.
Only this header comment was rewritten. Everything after it is unchanged.
-/

namespace Erdos167.FurediPrep

/-! ### Spec-Parity Definitions (`rfl` match to `Erdos167Def.lean`) -/

/-- Edge-disjoint triangle packing (matches `SimpleGraph.IsTrianglePacking` by `rfl`). -/
def IsTrianglePacking {V : Type*} [DecidableEq V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
  (T : Set (Finset V)).Pairwise (fun t₁ t₂ ↦ (t₁ ∩ t₂).card ≤ 1)

/-- Triangle-transversal upper bound `τ_3(G) ≤ k` (matches `SimpleGraph.CanBeMadeTriangleFree` by `rfl`). -/
def CanBeMadeTriangleFree {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ S.card ≤ k ∧
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- Split graph predicate (matches `Erdos167.IsSplitGraph` by `rfl`). -/
def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ

open Classical in
/-- Cut edges of `H` crossing `(A, Aᶜ)`. -/
noncomputable def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter (fun e ↦
    Sym2.lift ⟨fun u v ↦ (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A),
      by intro u v; exact propext ⟨fun h ↦ h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩),
        fun h ↦ h.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩) (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩ e)

/-- Dense Bipartite-Transversal Lemma (DBTL) property for a simple graph `H`. -/
def SatisfiesDBTL {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∃ A : Finset V, ∃ P : Finset (Finset V),
    IsTrianglePacking H P ∧ (H.edgeFinset \ cutEdges H A).card ≤ 2 * P.card

/-- Fractional triangle cover `c : Sym2 V → ℝ` of `H` (`c ≥ 0` and sum `≥ 1` on every triangle). -/
def IsFractionalTriangleCover {V : Type*} (H : SimpleGraph V) (c : Sym2 V → ℝ) : Prop :=
  (∀ e : Sym2 V, 0 ≤ c e) ∧
  (∀ u v z : V, H.Adj u v → H.Adj u z → H.Adj v z → 1 ≤ c s(u, v) + c s(u, z) + c s(v, z))

private theorem mem_cutEdges_mk_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) {u v : V} :
    s(u, v) ∈ cutEdges H A ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)) := by
  simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.lift_mk]

private theorem mem_monoEdges_mk_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) {u v : V} :
    s(u, v) ∈ H.edgeFinset \ cutEdges H A ↔
      H.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∉ A ∧ v ∉ A)) := by
  rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, mem_cutEdges_mk_iff]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨hadj, ?_⟩
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact Or.inl ⟨hu, hv⟩
    · exact (hnot ⟨hadj, Or.inl ⟨hu, hv⟩⟩).elim
    · exact (hnot ⟨hadj, Or.inr ⟨hu, hv⟩⟩).elim
    · exact Or.inr ⟨hu, hv⟩
  · rintro ⟨hadj, hmono⟩
    refine ⟨hadj, fun ⟨_, hcut⟩ ↦ ?_⟩
    rcases hmono with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 hv
    · exact h1 hu
    · exact hu h1
    · exact hv h2

private theorem cutEdges_subset_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) :
    cutEdges H A ⊆ H.edgeFinset := by
  classical
  exact Finset.filter_subset _ _

private theorem card_incident_edges_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (b : V) :
    (H.edgeFinset.filter (fun e ↦ b ∈ e)).card = H.degree b := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have himg : (H.neighborFinset b).image (fun v ↦ s(b, v)) = H.edgeFinset.filter (fun e ↦ b ∈ e) := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨v, hbv, rfl⟩
      exact ⟨hbv, Sym2.mem_mk_left b v⟩
    · intro ⟨he, hbe⟩
      cases e using Sym2.ind with
      | _ u v =>
        rw [Sym2.mem_iff] at hbe
        rcases hbe with rfl | rfl
        · exact ⟨v, he, rfl⟩
        · exact ⟨u, he.symm, Sym2.eq_swap⟩
  rw [← himg]
  refine Finset.card_image_of_injOn fun v₁ _ v₂ _ heq ↦ ?_
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
  · exact h
  · rfl

/-! ### Part 1: Füredi's 2015 Stability Theorem (`|E(F)| + τ_bip(F) ≤ ⌊n²/4⌋`) -/

/-- **Füredi's Stability Theorem (2015, exact ×4 form):**
Every finite triangle-free graph `F` on `n = Fintype.card V` vertices has a bipartition `A`
satisfying `4 * (F.edgeFinset.card + (F.edgeFinset \ cutEdges F A).card) ≤ n ^ 2`. -/
theorem furedi_stability_triangle_free_mul4 {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hfree : F.CliqueFree 3) :
    ∃ A : Finset V, 4 * (F.edgeFinset.card + (F.edgeFinset \ cutEdges F A).card) ≤ (Fintype.card V) ^ 2 := by
  classical
  by_cases hV_ne : (Finset.univ : Finset V).Nonempty
  · obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ F.degree v) hV_ne
    set Δ : ℕ := F.degree v₀
    let A : Finset V := F.neighborFinset v₀
    let B : Finset V := Finset.univ \ A
    have hA_card : A.card = Δ := SimpleGraph.card_neighborFinset_eq_degree F v₀
    have hB_card : B.card = Fintype.card V - Δ := by
      dsimp only [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]
    have hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ F.Adj a b := by
      intro a ha b hb hab
      have h1 : F.Adj v₀ a := (SimpleGraph.mem_neighborFinset F v₀ a).mp ha
      have h2 : F.Adj v₀ b := (SimpleGraph.mem_neighborFinset F v₀ b).mp hb
      apply hfree {v₀, a, b}
      refine ⟨fun p hp q hq hpq ↦ ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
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
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [F.ne_of_adj hab]
        · simp [F.ne_of_adj h1, F.ne_of_adj h2]
    -- Exact double-counting identity: |E(F)| + |E(F[B])| = ∑_{b ∈ B} deg_F(b)
    have hdouble : F.edgeFinset.card + (F.edgeFinset \ cutEdges F A).card = ∑ b ∈ B, F.degree b := by
      have hR : ∑ b ∈ B, F.degree b = ∑ e ∈ F.edgeFinset, (B.filter (fun b ↦ b ∈ e)).card := by
        calc
          ∑ b ∈ B, F.degree b
              = ∑ b ∈ B, (F.edgeFinset.filter (fun e ↦ b ∈ e)).card :=
                Finset.sum_congr rfl fun b _ ↦ (card_incident_edges_eq_degree F b).symm
          _ = ∑ b ∈ B, ∑ e ∈ F.edgeFinset, if b ∈ e then 1 else 0 :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
          _ = ∑ e ∈ F.edgeFinset, ∑ b ∈ B, if b ∈ e then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ F.edgeFinset, (B.filter (fun b ↦ b ∈ e)).card :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      rw [hR]
      have hterm : ∀ e ∈ F.edgeFinset,
          (B.filter (fun b ↦ b ∈ e)).card = 1 + if e ∈ F.edgeFinset \ cutEdges F A then 1 else 0 := by
        intro e he
        cases e using Sym2.ind with
        | _ u v =>
          have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          have hne : u ≠ v := F.ne_of_adj huv
          by_cases hcut : s(u, v) ∈ cutEdges F A
          · have hnotm : s(u, v) ∉ F.edgeFinset \ cutEdges F A := fun h ↦ (Finset.mem_sdiff.mp h).2 hcut
            simp only [hnotm, ↓reduceIte, add_zero]
            obtain ⟨_, ⟨huA, hvNA⟩ | ⟨huNA, hvA⟩⟩ := (mem_cutEdges_mk_iff F A).mp hcut
            · have hfilt : B.filter (fun b ↦ b ∈ s(u, v)) = {v} := by
                ext b
                simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton, B, Finset.mem_sdiff,
                  Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hbNA, rfl | rfl⟩
                  · exact (hbNA huA).elim
                  · rfl
                · rintro rfl
                  exact ⟨hvNA, Or.inr rfl⟩
              rw [hfilt, Finset.card_singleton]
            · have hfilt : B.filter (fun b ↦ b ∈ s(u, v)) = {u} := by
                ext b
                simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton, B, Finset.mem_sdiff,
                  Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hbNA, rfl | rfl⟩
                  · rfl
                  · exact (hbNA hvA).elim
                · rintro rfl
                  exact ⟨huNA, Or.inl rfl⟩
              rw [hfilt, Finset.card_singleton]
          · have hm : s(u, v) ∈ F.edgeFinset \ cutEdges F A := Finset.mem_sdiff.mpr ⟨he, hcut⟩
            simp only [hm, ↓reduceIte]
            obtain ⟨_, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩ := (mem_monoEdges_mk_iff F A).mp hm
            · exact (hA_indep u huA v hvA huv).elim
            · have hfilt : B.filter (fun b ↦ b ∈ s(u, v)) = {u, v} := by
                ext b
                simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton,
                  B, Finset.mem_sdiff, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨_, h⟩; exact h
                · rintro (rfl | rfl)
                  · exact ⟨huNA, Or.inl rfl⟩
                  · exact ⟨hvNA, Or.inr rfl⟩
              rw [hfilt, Finset.card_pair hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.card_filter]
      congr 1
      have hsub : F.edgeFinset \ cutEdges F A ⊆ F.edgeFinset := Finset.sdiff_subset
      have hfeq : F.edgeFinset.filter (fun e ↦ e ∈ F.edgeFinset \ cutEdges F A) =
          F.edgeFinset \ cutEdges F A := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
      rw [hfeq]
    have hsum_le : ∑ b ∈ B, F.degree b ≤ (Fintype.card V - Δ) * Δ := by
      calc
        ∑ b ∈ B, F.degree b ≤ ∑ _b ∈ B, Δ := Finset.sum_le_sum fun b _ ↦ hv₀_max b (Finset.mem_univ b)
        _ = B.card * Δ := by simp
        _ = (Fintype.card V - Δ) * Δ := by rw [hB_card]
    have hΔ_le : Δ ≤ Fintype.card V := by
      rw [← hA_card, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ A)
    have h4prod : 4 * ((Fintype.card V - Δ) * Δ) ≤ (Fintype.card V) ^ 2 := by
      have hZ : (4 * (((Fintype.card V - Δ) * Δ : ℕ) : ℤ)) ≤ ((Fintype.card V : ℤ)) ^ 2 := by
        have hcast : ((Fintype.card V - Δ : ℕ) : ℤ) = (Fintype.card V : ℤ) - (Δ : ℤ) := by
          zify [hΔ_le]
        push_cast
        rw [hcast]
        nlinarith [sq_nonneg ((Fintype.card V : ℤ) - 2 * (Δ : ℤ))]
      exact_mod_cast hZ
    exact ⟨A, by omega⟩
  · -- Empty vertex set: 0 edges!
    refine ⟨∅, ?_⟩
    have h0 : Fintype.card V = 0 := by
      rw [← Finset.card_univ, Finset.not_nonempty_iff_eq_empty.mp hV_ne, Finset.card_empty]
    have he0 : F.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      cases e using Sym2.ind with
      | _ u _ =>
        intro _
        exact (hV_ne ⟨u, Finset.mem_univ u⟩).elim
    rw [he0, h0]
    simp

/-- **Füredi's Stability Theorem (2015, exact `ℕ` floor form):**
For every finite triangle-free graph `F` on `n` vertices,
`∃ A : Finset V, F.edgeFinset.card + (F.edgeFinset \ cutEdges F A).card ≤ n ^ 2 / 4`. -/
theorem furedi_stability_triangle_free {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hfree : F.CliqueFree 3) :
    ∃ A : Finset V, F.edgeFinset.card + (F.edgeFinset \ cutEdges F A).card ≤ (Fintype.card V) ^ 2 / 4 := by
  obtain ⟨A, hA⟩ := furedi_stability_triangle_free_mul4 F hfree
  exact ⟨A, by omega⟩

/-! ### Part 2: Füredi–Transversal Stability & König-Triangle DBTL Corollary -/

/-- **Füredi–Transversal Stability Theorem:**
For every finite simple graph `H` on `n` vertices and every triangle transversal `S ⊆ H.edgeFinset`
(`(H.deleteEdges S).CliqueFree 3`), there exists a bipartition `A` such that
`H.edgeFinset.card + (H.edgeFinset \ cutEdges H A).card ≤ n ^ 2 / 4 + 2 * S.card`. -/
theorem furedi_transversal_stability {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset (Sym2 V))
    (hS_sub : S ⊆ H.edgeFinset)
    (hS_free : (H.deleteEdges (S : Set (Sym2 V))).CliqueFree 3) :
    ∃ A : Finset V,
      H.edgeFinset.card + (H.edgeFinset \ cutEdges H A).card ≤ (Fintype.card V) ^ 2 / 4 + 2 * S.card := by
  classical
  let F : SimpleGraph V := H.deleteEdges (S : Set (Sym2 V))
  obtain ⟨A, hF⟩ := furedi_stability_triangle_free F hS_free
  have hF_edges : F.edgeFinset = H.edgeFinset \ S := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff]
    cases e using Sym2.ind with
    | _ u v =>
      simp only [F, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Finset.mem_coe]
  have hE_add : F.edgeFinset.card + S.card = H.edgeFinset.card := by
    rw [hF_edges]
    exact Finset.card_sdiff_add_card_eq_card hS_sub
  have hmono_sub : H.edgeFinset \ cutEdges H A ⊆ (F.edgeFinset \ cutEdges F A) ∪ S := by
    intro e he
    by_cases heS : e ∈ S
    · exact Finset.mem_union_right _ heS
    · apply Finset.mem_union_left
      cases e using Sym2.ind with
      | _ u v =>
        obtain ⟨hadj, hmono⟩ := (mem_monoEdges_mk_iff H A).mp he
        exact (mem_monoEdges_mk_iff F A).mpr
          ⟨(SimpleGraph.deleteEdges_adj).mpr ⟨hadj, Finset.mem_coe.not.mpr heS⟩, hmono⟩
  have hmono_le : (H.edgeFinset \ cutEdges H A).card ≤ (F.edgeFinset \ cutEdges F A).card + S.card :=
    (Finset.card_le_card hmono_sub).trans (Finset.card_union_le _ _)
  exact ⟨A, by omega⟩

/-- **Corollary (`dbtl_of_konig_triangle_turan`):**
Every Turán-dense graph (`n ^ 2 / 4 ≤ H.edgeFinset.card`) that has a triangle transversal `S`
and a triangle packing `P` with `S.card ≤ P.card` satisfies `SatisfiesDBTL H`. -/
theorem dbtl_of_konig_triangle_turan {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hturan : (Fintype.card V) ^ 2 / 4 ≤ H.edgeFinset.card)
    (P : Finset (Finset V)) (hP : IsTrianglePacking H P)
    (S : Finset (Sym2 V)) (hS_sub : S ⊆ H.edgeFinset)
    (hS_free : (H.deleteEdges (S : Set (Sym2 V))).CliqueFree 3)
    (hkonig : S.card ≤ P.card) :
    SatisfiesDBTL H := by
  obtain ⟨A, hA⟩ := furedi_transversal_stability H S hS_sub hS_free
  exact ⟨A, P, hP, by omega⟩

/-! ### Part 3: Local-MaxCut Bound (`2 * τ_bip(H) ≤ |E(H)|`) -/

/-- **Local-MaxCut Bound:** Every finite simple graph `H` has a bipartition `A` with
`2 * (H.edgeFinset \ cutEdges H A).card ≤ H.edgeFinset.card`. -/
theorem exists_cut_two_mul_mono_le_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ A : Finset V, 2 * (H.edgeFinset \ cutEdges H A).card ≤ H.edgeFinset.card := by
  classical
  let allA : Finset (Finset V) := (Finset.univ : Finset V).powerset
  have hallA_ne : allA.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨A, _, hA_max⟩ := Finset.exists_max_image allA (fun S ↦ (cutEdges H S).card) hallA_ne
  refine ⟨A, ?_⟩
  -- For every vertex v, flipping v cannot increase |cutEdges H A|, so deg_mono(v) ≤ deg_cut(v)!
  have hv_le : ∀ v : V,
      ((H.edgeFinset \ cutEdges H A).filter (fun e ↦ v ∈ e)).card ≤
      ((cutEdges H A).filter (fun e ↦ v ∈ e)).card := by
    intro v
    let A' : Finset V := if v ∈ A then A.erase v else insert v A
    have hv_flip : v ∈ A' ↔ v ∉ A := by
      dsimp only [A']
      split_ifs with hv
      · simp [hv]
      · simp [hv]
    have hother_same : ∀ u : V, u ≠ v → (u ∈ A' ↔ u ∈ A) := by
      intro u huv
      dsimp only [A']
      split_ifs with hv
      · simp [Finset.mem_erase, huv]
      · simp [Finset.mem_insert, huv]
    have hmax' : (cutEdges H A').card ≤ (cutEdges H A).card :=
      hA_max A' (Finset.mem_powerset.mpr (Finset.subset_univ A'))
    -- Partition cutEdges H A and cutEdges H A' by whether v ∈ e
    have hsplit_card : ∀ (T : Finset (Sym2 V)),
        T.card = (T.filter (fun e ↦ v ∈ e)).card + (T.filter (fun e ↦ v ∉ e)).card := fun T ↦ by
      have hunion : T.filter (fun e ↦ v ∈ e) ∪ T.filter (fun e ↦ v ∉ e) = T := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (T.filter (fun e ↦ v ∈ e)) (T.filter (fun e ↦ v ∉ e)) :=
        Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hpartA := hsplit_card (cutEdges H A)
    have hpartA' := hsplit_card (cutEdges H A')
    have hnoninc_eq : (cutEdges H A').filter (fun e ↦ v ∉ e) = (cutEdges H A).filter (fun e ↦ v ∉ e) := by
      ext e
      simp only [Finset.mem_filter]
      cases e using Sym2.ind with
      | _ a b =>
        rw [mem_cutEdges_mk_iff, mem_cutEdges_mk_iff]
        constructor
        · rintro ⟨⟨hab, hcross⟩, hnv⟩
          have hav : a ≠ v := fun h ↦ hnv (h ▸ Sym2.mem_mk_left a b)
          have hbv : b ≠ v := fun h ↦ hnv (h ▸ Sym2.mem_mk_right a b)
          rw [hother_same a hav, hother_same b hbv] at hcross
          exact ⟨⟨hab, hcross⟩, hnv⟩
        · rintro ⟨⟨hab, hcross⟩, hnv⟩
          have hav : a ≠ v := fun h ↦ hnv (h ▸ Sym2.mem_mk_left a b)
          have hbv : b ≠ v := fun h ↦ hnv (h ▸ Sym2.mem_mk_right a b)
          rw [← hother_same a hav, ← hother_same b hbv] at hcross
          exact ⟨⟨hab, hcross⟩, hnv⟩
    have hinc_eq : (cutEdges H A').filter (fun e ↦ v ∈ e) =
        (H.edgeFinset \ cutEdges H A).filter (fun e ↦ v ∈ e) := by
      ext e
      simp only [Finset.mem_filter]
      cases e using Sym2.ind with
      | _ a b =>
        rw [mem_cutEdges_mk_iff, mem_monoEdges_mk_iff]
        constructor
        · rintro ⟨⟨hab, hcross⟩, hve⟩
          refine ⟨⟨hab, ?_⟩, hve⟩
          rw [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · have hbv : b ≠ v := (H.ne_of_adj hab).symm
            rw [hv_flip, hother_same b hbv] at hcross
            rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨not_not.mp h1, h2⟩
          · have hav : a ≠ v := H.ne_of_adj hab
            rw [hv_flip, hother_same a hav] at hcross
            rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, not_not.mp h2⟩
            · exact Or.inr ⟨h1, h2⟩
        · rintro ⟨⟨hab, hmono⟩, hve⟩
          refine ⟨⟨hab, ?_⟩, hve⟩
          rw [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · have hbv : b ≠ v := (H.ne_of_adj hab).symm
            rw [hv_flip, hother_same b hbv]
            rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨not_not.mpr h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
          · have hav : a ≠ v := H.ne_of_adj hab
            rw [hv_flip, hother_same a hav]
            rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, not_not.mpr h2⟩
            · exact Or.inr ⟨h1, h2⟩
    rw [hnoninc_eq, hinc_eq] at hpartA'
    omega
  -- Sum over all vertices v: ∑_v |S.filter (v ∈ ·)| = 2 * |S| for any subset S ⊆ H.edgeFinset!
  have hsum_two : ∀ S : Finset (Sym2 V), S ⊆ H.edgeFinset →
      ∑ v : V, (S.filter (fun e ↦ v ∈ e)).card = 2 * S.card := by
    intro S hS
    calc
      ∑ v : V, (S.filter (fun e ↦ v ∈ e)).card
          = ∑ v : V, ∑ e ∈ S, if v ∈ e then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ e ∈ S, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ S, ((Finset.univ : Finset V).filter (fun v ↦ v ∈ e)).card :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ _e ∈ S, 2 := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            cases e using Sym2.ind with
            | _ a b =>
              have hab : a ≠ b := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hS he))
              have hfeq : (Finset.univ : Finset V).filter (fun v ↦ v ∈ s(a, b)) = {a, b} := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
                  Finset.mem_insert, Finset.mem_singleton]
              rw [hfeq, Finset.card_pair hab]
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle_sum : ∑ v : V, ((H.edgeFinset \ cutEdges H A).filter (fun e ↦ v ∈ e)).card ≤
      ∑ v : V, ((cutEdges H A).filter (fun e ↦ v ∈ e)).card :=
    Finset.sum_le_sum fun v _ ↦ hv_le v
  rw [hsum_two _ Finset.sdiff_subset, hsum_two _ (cutEdges_subset_edgeFinset H A)] at hle_sum
  have htot := Finset.card_sdiff_add_card_eq_card (cutEdges_subset_edgeFinset H A)
  omega

/-! ### Part 4: Sharp Fractional Mantel Theorem (`|E(H)| - (3/2) ν_3^*(H) ≤ n²/4`) -/

/-- **Fractional Mantel Theorem (Sharp on both `K_{n/2, n/2}` and asymptotically `K_n`):**
For every finite simple graph `H` on `n = Fintype.card V` vertices and every fractional triangle
cover `c : Sym2 V → ℝ` (`IsFractionalTriangleCover H c`),
`(H.edgeFinset.card : ℝ) - (3 / 2 : ℝ) * (∑ e ∈ H.edgeFinset, c e) ≤ ((n : ℝ) ^ 2) / 4`. -/
theorem fractional_mantel_triangle_cover {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → ℝ)
    (hc : IsFractionalTriangleCover H c) :
    (H.edgeFinset.card : ℝ) - (3 / 2 : ℝ) * (∑ e ∈ H.edgeFinset, c e) ≤ ((Fintype.card V : ℝ) ^ 2) / 4 := by
  classical
  -- Step 1: Handle n ≤ 1 trivially (0 edges!)
  by_cases hn2 : 2 ≤ Fintype.card V
  · -- Define truncated edge weights w(u, v) = max(0, 1 - (3/2) c(u, v)) on edges of H
    let w : V → V → ℝ := fun u v ↦ if H.Adj u v then max 0 (1 - (3 / 2 : ℝ) * c s(u, v)) else 0
    have hw_nonneg : ∀ u v, 0 ≤ w u v := fun u v ↦ by
      dsimp only [w]
      split_ifs
      · exact le_max_left _ _
      · exact le_refl 0
    have hw_le_one : ∀ u v, w u v ≤ 1 := fun u v ↦ by
      dsimp only [w]
      split_ifs
      · refine max_le (by norm_num) ?_
        linarith [hc.1 s(u, v)]
      · norm_num
    have hw_symm : ∀ u v, w u v = w v u := fun u v ↦ by
      dsimp only [w]
      by_cases h : H.Adj u v
      · simp only [h, h.symm, ↓reduceIte, Sym2.eq_swap]
      · have h' : ¬ H.Adj v u := fun hv ↦ h hv.symm
        simp only [h, h', ↓reduceIte]
    have hw_self : ∀ u, w u u = 0 := fun u ↦ by
      dsimp only [w]
      simp only [H.loopless.irrefl u, ↓reduceIte]
    -- Step 2: Key triple inequality 2(ab + bc + ca) ≤ a + b + c for every distinct triple (u, v, z)!
    have hw_triple : ∀ u v z : V, u ≠ v → u ≠ z → v ≠ z →
        2 * (w u v * w u z + w u v * w v z + w u z * w v z) ≤ w u v + w u z + w v z := by
      intro u v z _ _ _
      set a := w u v
      set b := w u z
      set g := w v z
      have ha0 : 0 ≤ a := hw_nonneg u v
      have hb0 : 0 ≤ b := hw_nonneg u z
      have hg0 : 0 ≤ g := hw_nonneg v z
      have ha1 : a ≤ 1 := hw_le_one u v
      have hb1 : b ≤ 1 := hw_le_one u z
      have hg1 : g ≤ 1 := hw_le_one v z
      by_cases hap : 0 < a
      · by_cases hbp : 0 < b
        · by_cases hgp : 0 < g
          · -- All three weights strictly positive -> {u, v, z} is a triangle of H, so a + b + g ≤ 3/2!
            have huv : H.Adj u v := by
              by_contra hna
              have : a = 0 := by dsimp only [a, w]; simp only [hna, ↓reduceIte]
              linarith
            have huz : H.Adj u z := by
              by_contra hna
              have : b = 0 := by dsimp only [b, w]; simp only [hna, ↓reduceIte]
              linarith
            have hvz : H.Adj v z := by
              by_contra hna
              have : g = 0 := by dsimp only [g, w]; simp only [hna, ↓reduceIte]
              linarith
            have ha_eq : a = 1 - (3 / 2 : ℝ) * c s(u, v) := by
              dsimp only [a, w] at hap ⊢
              simp only [huv, ↓reduceIte] at hap ⊢
              exact max_eq_right (by
                by_contra hlt; push Not at hlt
                have := max_eq_left hlt.le; linarith)
            have hb_eq : b = 1 - (3 / 2 : ℝ) * c s(u, z) := by
              dsimp only [b, w] at hbp ⊢
              simp only [huz, ↓reduceIte] at hbp ⊢
              exact max_eq_right (by
                by_contra hlt; push Not at hlt
                have := max_eq_left hlt.le; linarith)
            have hg_eq : g = 1 - (3 / 2 : ℝ) * c s(v, z) := by
              dsimp only [g, w] at hgp ⊢
              simp only [hvz, ↓reduceIte] at hgp ⊢
              exact max_eq_right (by
                by_contra hlt; push Not at hlt
                have := max_eq_left hlt.le; linarith)
            have hcov := hc.2 u v z huv huz hvz
            have hsum_le : a + b + g ≤ 3 / 2 := by linarith
            -- 3(ab + bg + ga) ≤ (a + b + g)^2 ≤ (3/2)(a + b + g) -> 2(ab + bg + ga) ≤ a + b + g!
            nlinarith [sq_nonneg (a - b), sq_nonneg (b - g), sq_nonneg (g - a)]
          · have hg_eq : g = 0 := le_antisymm (not_lt.mp hgp) hg0
            rw [hg_eq]; nlinarith
        · have hb_eq : b = 0 := le_antisymm (not_lt.mp hbp) hb0
          rw [hb_eq]; nlinarith
      · have ha_eq : a = 0 := le_antisymm (not_lt.mp hap) ha0
        rw [ha_eq]; nlinarith
    -- Step 3: Weighted degrees d(u) = ∑_v w(u, v) and total S = ∑_u d(u) = 2 * W!
    let d : V → ℝ := fun u ↦ ∑ v : V, w u v
    let S : ℝ := ∑ u : V, d u
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hw_nonneg u v
    -- Show S = 2 * ∑_{e ∈ H.edgeFinset} max 0 (1 - 3/2 * c e)
    let fE : Sym2 V → ℝ := fun e ↦ max 0 (1 - (3 / 2 : ℝ) * c e)
    have hS_eq_two_W : S = 2 * ∑ e ∈ H.edgeFinset, fE e := by
      -- Sum over ordered pairs (u, v) ∈ univ × univ vs unordered edges e ∈ H.edgeFinset
      have h1 : S = ∑ p ∈ (Finset.univ : Finset (V × V)), w p.1 p.2 := by
        dsimp only [S, d]
        rw [← Finset.sum_product', Finset.univ_product_univ]
      have h2 : ∑ p ∈ (Finset.univ : Finset (V × V)), w p.1 p.2 =
          ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ H.Adj p.1 p.2), fE s(p.1, p.2) := by
        rw [Finset.sum_filter]
      have h3 : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ H.Adj p.1 p.2), fE s(p.1, p.2) =
          ∑ e ∈ H.edgeFinset, ∑ p ∈ ((Finset.univ : Finset (V × V)).filter (fun p ↦ H.Adj p.1 p.2)).filter
            (fun p ↦ s(p.1, p.2) = e), fE s(p.1, p.2) := by
        refine (Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2)) ?_ _).symm
        intro p hp
        exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
      have h4 : ∀ e ∈ H.edgeFinset,
          ∑ p ∈ ((Finset.univ : Finset (V × V)).filter (fun p ↦ H.Adj p.1 p.2)).filter
            (fun p ↦ s(p.1, p.2) = e), fE s(p.1, p.2) = 2 * fE e := by
        intro e he
        cases e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          have hne : a ≠ b := H.ne_of_adj hab
          have hfib : ((Finset.univ : Finset (V × V)).filter (fun p ↦ H.Adj p.1 p.2)).filter
              (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
          rw [hfib, Finset.sum_pair (fun h ↦ hne (Prod.mk.inj h).1), Sym2.eq_swap]
          ring
      rw [h1, h2, h3, Finset.sum_congr rfl h4, ← Finset.mul_sum]
    -- Step 4: Bound ∑_u d(u)^2 ≤ (n / 2) * S via cyclic averaging on ordered distinct triples!
    let triples : Finset (V × V × V) :=
      (Finset.univ : Finset (V × V × V)).filter (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    have hsum_d_sq_eq : ∑ u : V, (d u) ^ 2 =
        (∑ u : V, ∑ v : V, (w u v) ^ 2) + ∑ t ∈ triples, w t.1 t.2.1 * w t.1 t.2.2 := by
      have hsplit : ∀ u : V, (d u) ^ 2 =
          (∑ v : V, (w u v) ^ 2) +
          ∑ v : V, ∑ z ∈ (Finset.univ : Finset V).erase v, w u v * w u z := by
        intro u
        dsimp only [d]
        rw [sq, Finset.sum_mul]
        calc
          ∑ v : V, w u v * ∑ z : V, w u z
              = ∑ v : V, ∑ z : V, w u v * w u z := Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ v : V, (w u v * w u v + ∑ z ∈ (Finset.univ : Finset V).erase v, w u v * w u z) :=
                Finset.sum_congr rfl fun v _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
          _ = (∑ v : V, (w u v) ^ 2) +
                ∑ v : V, ∑ z ∈ (Finset.univ : Finset V).erase v, w u v * w u z := by
                rw [Finset.sum_add_distrib]
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, Finset.sum_add_distrib]
      congr 1
      -- Match ∑ u, ∑ v, ∑ z ∈ univ.erase v, w u v * w u z with ∑ t ∈ triples, w t.1 t.2.1 * w t.1 t.2.2
      rw [Finset.sum_filter]
      have hprod : ∑ t : V × V × V, (if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then w t.1 t.2.1 * w t.1 t.2.2 else 0) =
          ∑ u : V, ∑ v : V, ∑ z : V, (if u ≠ v ∧ u ≠ z ∧ v ≠ z then w u v * w u z else 0) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun t _ ↦ ((t.1, t.2.1), t.2.2)) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ by
            rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          (fun p _ ↦ ⟨(p.1.1, p.1.2, p.2), Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hprod]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hv0 : (if u ≠ v ∧ u ≠ v ∧ v ≠ v then w u v * w u v else 0) = 0 := by simp
      rw [hv0, zero_add]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzv : v ≠ z := (Finset.mem_erase.mp hz).1.symm
      by_cases huv : u = v
      · subst huv; simp [hw_self]
      · by_cases huz : u = z
        · subst huz; simp [hw_self]
        · split_ifs with h
          · rfl
          · exact (h ⟨huv, huz, hzv⟩).elim
    have hdiag_le : ∑ u : V, ∑ v : V, (w u v) ^ 2 ≤ S := by
      dsimp only [S, d]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      nlinarith [hw_nonneg u v, hw_le_one u v]
    -- Cyclic rotation invariance on `triples`!
    let rot : V × V × V → V × V × V := fun t ↦ (t.2.1, t.2.2, t.1)
    have hrot_sum : ∀ f : V × V × V → ℝ, ∑ t ∈ triples, f (rot t) = ∑ t ∈ triples, f t := by
      intro f
      refine Finset.sum_bij (fun t _ ↦ rot t) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23, h12.symm, h13.symm⟩
      · intro a _ b _ h
        rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
        dsimp only [rot] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · intro b hb
        rcases b with ⟨b1, b2, b3⟩
        rcases Finset.mem_filter.mp hb with ⟨_, h12, h13, h23⟩
        exact ⟨(b3, b1, b2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13.symm, h23.symm, h12⟩, rfl⟩
    let T3 : ℝ := ∑ t ∈ triples, w t.1 t.2.1 * w t.1 t.2.2
    have hT3_rot1 : T3 = ∑ t ∈ triples, w t.1 t.2.1 * w t.2.1 t.2.2 := by
      dsimp only [T3]
      rw [← hrot_sum (fun t ↦ w t.1 t.2.1 * w t.1 t.2.2)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [rot]; rw [hw_symm t.2.1 t.1]; ring
    have hT3_rot2 : T3 = ∑ t ∈ triples, w t.1 t.2.2 * w t.2.1 t.2.2 := by
      rw [hT3_rot1, ← hrot_sum (fun t ↦ w t.1 t.2.1 * w t.2.1 t.2.2)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [rot]; rw [hw_symm t.2.2 t.1]; ring
    -- Sum of single edge weights over triples = (n - 2) * S!
    have hsingle_tri : ∑ t ∈ triples, w t.1 t.2.1 = ((Fintype.card V : ℝ) - 2) * S := by
      have hcard_z : ∀ u v : V, u ≠ v →
          (((Finset.univ : Finset V).erase u).erase v).card = Fintype.card V - 2 := fun u v huv ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        omega
      have h1 : ∑ t ∈ triples, w t.1 t.2.1 =
          ∑ u : V, ∑ v : V, ∑ z : V, (if u ≠ v ∧ u ≠ z ∧ v ≠ z then w u v else 0) := by
        rw [Finset.sum_filter, ← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun t _ ↦ ((t.1, t.2.1), t.2.2)) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ by
            rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
            simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          (fun p _ ↦ ⟨(p.1.1, p.1.2, p.2), Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have h2 : ∀ u v : V,
          ∑ z : V, (if u ≠ v ∧ u ≠ z ∧ v ≠ z then w u v else 0) = ((Fintype.card V - 2 : ℕ) : ℝ) * w u v := by
        intro u v
        by_cases huv : u = v
        · subst huv; simp [hw_self]
        · have hfeq : (Finset.univ : Finset V).filter (fun z ↦ u ≠ v ∧ u ≠ z ∧ v ≠ z) =
              ((Finset.univ : Finset V).erase u).erase v := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨huv, h2.symm, h1.symm⟩⟩
          rw [← Finset.sum_filter, hfeq, Finset.sum_const, hcard_z u v huv, nsmul_eq_mul]
      rw [h1]
      simp_rw [h2, ← Finset.mul_sum]
      have hcast : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 := by
        exact_mod_cast (by zify [hn2] : ((Fintype.card V - 2 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 2)
      rw [hcast]
    have hsingle_13 : ∑ t ∈ triples, w t.1 t.2.2 = ((Fintype.card V : ℝ) - 2) * S := by
      have hinv : ∑ t ∈ triples, w t.1 t.2.2 = ∑ t ∈ triples, w t.1 t.2.1 := by
        refine Finset.sum_bij (fun t _ ↦ (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13, h12, h23.symm⟩
        · intro a _ b _ h
          rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · intro b hb
          rcases b with ⟨b1, b2, b3⟩
          rcases Finset.mem_filter.mp hb with ⟨_, h12, h13, h23⟩
          exact ⟨(b1, b3, b2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13, h12, h23.symm⟩, rfl⟩
      rw [hinv, hsingle_tri]
    have hsingle_23 : ∑ t ∈ triples, w t.2.1 t.2.2 = ((Fintype.card V : ℝ) - 2) * S := by
      rw [← hrot_sum (fun t ↦ w t.1 t.2.1)] at hsingle_tri
      exact hsingle_tri
    have h6T3_le : 6 * T3 ≤ 3 * (((Fintype.card V : ℝ) - 2) * S) := by
      have h6eq : 6 * T3 = ∑ t ∈ triples,
          2 * (w t.1 t.2.1 * w t.1 t.2.2 + w t.1 t.2.1 * w t.2.1 t.2.2 + w t.1 t.2.2 * w t.2.1 t.2.2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← hT3_rot1, ← hT3_rot2]
        ring
      rw [h6eq]
      calc
        ∑ t ∈ triples, 2 * (w t.1 t.2.1 * w t.1 t.2.2 + w t.1 t.2.1 * w t.2.1 t.2.2 + w t.1 t.2.2 * w t.2.1 t.2.2)
            ≤ ∑ t ∈ triples, (w t.1 t.2.1 + w t.1 t.2.2 + w t.2.1 t.2.2) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
              exact hw_triple t.1 t.2.1 t.2.2 h12 h13 h23
        _ = (∑ t ∈ triples, w t.1 t.2.1) + (∑ t ∈ triples, w t.1 t.2.2) + ∑ t ∈ triples, w t.2.1 t.2.2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = 3 * (((Fintype.card V : ℝ) - 2) * S) := by
              rw [hsingle_tri, hsingle_13, hsingle_23]; ring
    have hsum_d_sq_le : ∑ u : V, (d u) ^ 2 ≤ ((Fintype.card V : ℝ) / 2) * S := by
      have hT3_le : T3 ≤ (((Fintype.card V : ℝ) - 2) / 2) * S := by linarith
      have : ∑ u : V, (d u) ^ 2 = (∑ u : V, ∑ v : V, (w u v) ^ 2) + T3 := hsum_d_sq_eq
      linarith
    -- Step 5: Cauchy-Schwarz S^2 ≤ n * ∑_u d(u)^2 ≤ (n^2 / 2) * S  =>  S ≤ n^2 / 2!
    have hCS : S ^ 2 ≤ (Fintype.card V : ℝ) * ∑ u : V, (d u) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := d)
      simpa [S] using h
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hS_sq_le : S ^ 2 ≤ ((Fintype.card V : ℝ) ^ 2 / 2) * S := by
      calc
        S ^ 2 ≤ (Fintype.card V : ℝ) * ∑ u : V, (d u) ^ 2 := hCS
        _ ≤ (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) / 2) * S) :=
              mul_le_mul_of_nonneg_left hsum_d_sq_le hn_nonneg
        _ = ((Fintype.card V : ℝ) ^ 2 / 2) * S := by ring
    have hS_le : S ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
      by_cases hS0 : S = 0
      · rw [hS0]; positivity
      · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
        nlinarith
    -- Step 6: Unwrap S = 2 * ∑ fE e ≥ 2 * (|E(H)| - (3/2) ∑ c e)!
    have hlin_le_fE : (H.edgeFinset.card : ℝ) - (3 / 2 : ℝ) * (∑ e ∈ H.edgeFinset, c e) ≤
        ∑ e ∈ H.edgeFinset, fE e := by
      have hsum_lin : (H.edgeFinset.card : ℝ) - (3 / 2 : ℝ) * (∑ e ∈ H.edgeFinset, c e) =
          ∑ e ∈ H.edgeFinset, (1 - (3 / 2 : ℝ) * c e) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rw [hsum_lin]
      exact Finset.sum_le_sum fun e _ ↦ le_max_right _ _
    linarith
  · -- n ≤ 1: edgeFinset is empty, LHS ≤ 0 ≤ n²/4!
    have he0 : H.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      cases e using Sym2.ind with
      | _ u v =>
        intro he
        have huv : u ≠ v := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
        have hpair : ({u, v} : Finset V).card ≤ (Finset.univ : Finset V).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_pair huv, Finset.card_univ] at hpair
        omega
    rw [he0]
    simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty, mul_zero, sub_self]
    positivity

/-! ### Part 5: Unconditional Fractional DBTL for `5 * |E(H)| ≥ 2 * n²` -/

/-- **Unconditional Fractional DBTL for Dense Graphs (`|E(H)| ≥ (2/5) n²`):**
Combining `exists_cut_two_mul_mono_le_edges` (`2 τ_bip(H) ≤ |E(H)|`) with our sharp
`fractional_mantel_triangle_cover` (`ν_3^*(H) ≥ (2/3)(|E(H)| - n²/4)`), EVERY finite simple graph
`H` with `2 * n² ≤ 5 * |E(H)|` and EVERY fractional triangle cover `c` of `H` has a bipartition
`A` satisfying `((H.edgeFinset \ cutEdges H A).card : ℝ) ≤ 2 * ∑ e ∈ H.edgeFinset, c e`. -/
theorem fractional_dbtl_of_five_mul_edges_ge_two_sq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdense : 2 * (Fintype.card V) ^ 2 ≤ 5 * H.edgeFinset.card)
    (c : Sym2 V → ℝ)
    (hc : IsFractionalTriangleCover H c) :
    ∃ A : Finset V, ((H.edgeFinset \ cutEdges H A).card : ℝ) ≤ 2 * ∑ e ∈ H.edgeFinset, c e := by
  obtain ⟨A, hA⟩ := exists_cut_two_mul_mono_le_edges H
  have hmantel := fractional_mantel_triangle_cover H c hc
  have hA_R : 2 * ((H.edgeFinset \ cutEdges H A).card : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
    exact_mod_cast hA
  have hdense_R : 2 * ((Fintype.card V : ℝ) ^ 2) ≤ 5 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast hdense
  exact ⟨A, by linarith⟩

end Erdos167.FurediPrep
