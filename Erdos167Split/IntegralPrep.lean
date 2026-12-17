import Mathlib

/-!
# Supporting lemmas: integral DBTL for `ν₃ ≤ 1` and the non-bipartite triangle-free edge bound

Imported by `Erdos167Split/CardSeven.lean`. Its main contents:

* `four_mul_edges_le_of_cliqueFree_three_not_bipartite`: a triangle-free graph on `n` vertices that
  is not bipartite has `4 * |E| ≤ (n - 1)^2 + 4` (the same statement as in
  `Erdos167Split/Reduction.lean`, proved here again in this namespace).
* Lemmas turning a small triangle transversal into a bipartition with few monochromatic edges when
  the graph is dense and has many vertices.
* DBTL for dense graphs with at most one edge-disjoint triangle, and Tuza's inequality for graphs
  with at most one edge-disjoint triangle.
* Triangle packings built from a matching in the neighbourhood of a vertex.

The definitions `IsTrianglePacking`, `CanBeMadeTriangleFree`, `IsSplitGraph`, `cutEdges` and
`SatisfiesDBTL` of this namespace have the same bodies as the corresponding definitions in
`Erdos167Split/Definitions.lean` and `Erdos167Split/DBTLPrep.lean`.

These declarations are kernel-checked as part of the build, but only the declarations listed in
`Audit.lean` are claims of this repository.

Provenance: `experiments/shared_specs/Erdos167IntegralPrep.lean` of the development repository.
Only this header comment was rewritten. Everything after it is unchanged.
-/

namespace Erdos167.IntegralPrep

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

/-- Fixed packing-number specialization of Tuza's conjecture (matches `Erdos167.erdos_167_nu_le_stmt` by `rfl`). -/
def erdos_167_nu_le_stmt (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k)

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

/-! ### Private Helpers -/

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

private theorem isNClique_three_triple {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v w : V}
    (huv : H.Adj u v) (huw : H.Adj u w) (hvw : H.Adj v w) :
    H.IsNClique 3 {u, v, w} := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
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
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [H.ne_of_adj hvw]
    · simp [H.ne_of_adj huv, H.ne_of_adj huw]

private theorem exists_triangle_of_not_cliqueFree_three {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (h : ¬ H.CliqueFree 3) :
    ∃ u v w : V, H.Adj u v ∧ H.Adj u w ∧ H.Adj v w := by
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.2
  refine ⟨u, v, w, ?_, ?_, ?_⟩
  · exact ht.1 (by simp) (by simp) huv
  · exact ht.1 (by simp) (by simp) huw
  · exact ht.1 (by simp) (by simp) hvw

private theorem not_cliqueFree_three_of_adj {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v w : V}
    (huv : H.Adj u v) (huw : H.Adj u w) (hvw : H.Adj v w) :
    ¬ H.CliqueFree 3 :=
  fun hfree ↦ hfree {u, v, w} (isNClique_three_triple huv huw hvw)

private theorem edgeFinset_deleteEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset (Sym2 V))
    [DecidableRel (H.deleteEdges (S : Set (Sym2 V))).Adj] :
    (H.deleteEdges (S : Set (Sym2 V))).edgeFinset = H.edgeFinset \ S := by
  ext e
  cases e using Sym2.ind with
  | _ u v =>
    simp [SimpleGraph.mem_edgeFinset]

private theorem mono_le_mono_deleteEdges_add_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset (Sym2 V))
    [DecidableRel (H.deleteEdges (S : Set (Sym2 V))).Adj] (A : Finset V) :
    (H.edgeFinset \ cutEdges H A).card ≤
      ((H.deleteEdges (S : Set (Sym2 V))).edgeFinset \
        cutEdges (H.deleteEdges (S : Set (Sym2 V))) A).card + S.card := by
  let F := H.deleteEdges (S : Set (Sym2 V))
  have hsub : H.edgeFinset \ cutEdges H A ⊆ (F.edgeFinset \ cutEdges F A) ∪ S := by
    intro e he
    cases e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, hside⟩ := (mem_monoEdges_mk_iff H A).mp he
      by_cases heS : s(u, v) ∈ S
      · exact Finset.mem_union_right _ heS
      · refine Finset.mem_union_left _ ?_
        rw [mem_monoEdges_mk_iff]
        exact ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hadj, heS⟩, hside⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-! ### Part 1: Erdős (1962) Non-Bipartite Bound & Large-`n` Transversal-to-Bipartite DBTL -/

/-- **Erdős (1962) Structural Theorem:**
Every finite triangle-free graph `H` on `n = Fintype.card V` vertices that is not bipartite
satisfies `4 * H.edgeFinset.card ≤ (n - 1)² + 4`. -/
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
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ H.Adj u v := by
    intro u hu v hv huv
    exact not_cliqueFree_three_of_adj
      ((SimpleGraph.mem_neighborFinset H v₀ u).mp hu)
      ((SimpleGraph.mem_neighborFinset H v₀ v).mp hv) huv hfree
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr (hnbip A)
  cases e₀ using Sym2.ind with
  | _ x y =>
    obtain ⟨hxy_adj, ⟨hxA, hyA⟩ | ⟨hxNA, hyNA⟩⟩ := (mem_monoEdges_mk_iff H A).mp he₀
    · exact (hA_indep x hxA y hyA hxy_adj).elim
    · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxNA⟩
      have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNA⟩
      have hxy_ne : x ≠ y := H.ne_of_adj hxy_adj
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
          exact not_cliqueFree_three_of_adj hxy_adj
            ((SimpleGraph.mem_neighborFinset H x z).mp (Finset.mem_inter.mp hz1).1)
            ((SimpleGraph.mem_neighborFinset H y z).mp (Finset.mem_inter.mp hz2).1) hfree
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
          have hΔ_le' : Δ ≤ Fintype.card V := by omega
          have h1_le : 1 ≤ Fintype.card V - Δ := by omega
          have hcast : (H.edgeFinset.card : ℤ) ≤ (((Fintype.card V - Δ - 1) * Δ + 1 : ℕ) : ℤ) := by
            exact_mod_cast hnat
          zify [hΔ_le', h1_le] at hcast
          linarith
        have hsq : (0 : ℤ) ≤ (2 * (Δ : ℤ) - ((Fintype.card V : ℤ) - 1)) ^ 2 := sq_nonneg _
        have hcast1 : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by
          zify [h1]
        rw [hcast1]
        nlinarith
      exact_mod_cast hZ

/-- **Dense Triangle-Free Bipartiteness (`dbtl_of_nu_zero`):**
Every triangle-free graph on `n` vertices with `n.choose 2 < 2 * |E(H)|` is bipartite. -/
theorem exists_bipartite_cut_of_cliqueFree_three_dense {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hfree : H.CliqueFree 3)
    (hdense : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card) :
    ∃ A : Finset V, H.edgeFinset \ cutEdges H A = ∅ := by
  classical
  by_contra hnone
  push Not at hnone
  have hub := four_mul_edges_le_of_cliqueFree_three_not_bipartite H hfree (fun A ↦ (hnone A).ne_empty)
  set n := Fintype.card V
  have h2ch := two_mul_choose_two n
  have h4m : n * (n - 1) + 2 ≤ 4 * H.edgeFinset.card := by omega
  have h4ge : 4 ≤ n := by
    by_contra hlt
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with hn | hn | hn | hn
    · apply (hnone ∅).ne_empty
      ext e; simp only [Finset.notMem_empty, iff_false]
      cases e using Sym2.ind with
      | _ u _ =>
        intro _
        have := Fintype.card_pos_iff.mpr ⟨u⟩
        omega
    · have : H.edgeFinset = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]
        cases e using Sym2.ind with
        | _ u v =>
          intro he
          have huv := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
          have hp := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
          rw [Finset.card_pair huv, Finset.card_univ] at hp; omega
      exact (hnone ∅).ne_empty (by simp [this])
    · -- n = 2: at most 1 edge, pick {u} to cut it
      have hcard_le1 : H.edgeFinset.card ≤ 1 := by
        have hch : H.edgeFinset.card ≤ n.choose 2 := H.card_edgeFinset_le_card_choose_two
        rw [hn] at hch; norm_num at hch; exact hch
      have hch2 : n.choose 2 = 1 := by rw [hn]; rfl
      have hcard1 : H.edgeFinset.card = 1 := by omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
      cases e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp (by rw [he]; exact Finset.mem_singleton_self _)
        apply (hnone {u}).ne_empty
        ext e'
        simp only [Finset.mem_sdiff, he, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact not_not.mpr ((mem_cutEdges_mk_iff H {u}).mpr ⟨huv, Or.inl ⟨Finset.mem_singleton_self u,
          by simp [(H.ne_of_adj huv).symm]⟩⟩)
    · -- n = 3: triangle-free with ≥ 2 edges is P_3, cut at the middle vertex
      have hVne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ H.degree v) hVne
      apply (hnone (H.neighborFinset v₀)).ne_empty
      ext e
      cases e using Sym2.ind with
      | _ x y =>
        simp only [Finset.notMem_empty, iff_false]
        intro hm
        obtain ⟨hxy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := (mem_monoEdges_mk_iff H (H.neighborFinset v₀)).mp hm
        · exact not_cliqueFree_three_of_adj
            ((SimpleGraph.mem_neighborFinset H v₀ x).mp hx)
            ((SimpleGraph.mem_neighborFinset H v₀ y).mp hy) hxy hfree
        · have hvx : v₀ ≠ x := by
            intro h; rw [h] at hy
            exact hy ((SimpleGraph.mem_neighborFinset H x y).mpr hxy)
          have hvy : v₀ ≠ y := by
            intro h; rw [h] at hx
            exact hx ((SimpleGraph.mem_neighborFinset H y x).mpr hxy.symm)
          have h3 : ({v₀, x, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [H.ne_of_adj hxy]
            · simp [hvx, hvy]
          have hall : ({v₀, x, y} : Finset V) = Finset.univ :=
            Finset.eq_univ_of_card _ (by omega)
          have hdeg0 : H.degree v₀ = 0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
            ext z
            simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
            have hz : z ∈ ({v₀, x, y} : Finset V) := by rw [hall]; exact Finset.mem_univ z
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz | hz
            · rw [hz]; exact H.loopless.irrefl v₀
            · rw [hz]; intro h; exact hx ((SimpleGraph.mem_neighborFinset H v₀ x).mpr h)
            · rw [hz]; intro h; exact hy ((SimpleGraph.mem_neighborFinset H v₀ y).mpr h)
          have hdegx : H.degree x = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ hv₀ x (Finset.mem_univ x))
          have hxpos : 0 < H.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset H x y).mpr hxy⟩
          omega
  -- Now n ≥ 4: (n - 1)^2 + 4 = n^2 - 2n + 5 < n^2 - n + 2 = n*(n-1) + 2!
  have hZ : ((n - 1 : ℕ) : ℤ) ^ 2 + 4 < (n : ℤ) * ((n - 1 : ℕ) : ℤ) + 2 := by
    have h1 : 1 ≤ n := by omega
    zify [h1]
    nlinarith
  have hnat : (n - 1) ^ 2 + 4 < n * (n - 1) + 2 := by exact_mod_cast hZ
  omega

/-- **Large-`n` Transversal-to-Bipartite Cut Bound:**
If `n.choose 2 < 2 * |E(H)|` and `S ⊆ H.edgeFinset` is a triangle transversal with
`4 * S.card + 4 ≤ n`, then `H.deleteEdges S` is bipartite and `∃ A, |mono(A)| ≤ S.card`. -/
theorem exists_cut_mono_le_transversal_of_large_n {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset (Sym2 V))
    (hSsub : S ⊆ H.edgeFinset)
    (hSfree : (H.deleteEdges (S : Set (Sym2 V))).CliqueFree 3)
    (hdense : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hlarge : 4 * S.card + 4 ≤ Fintype.card V) :
    ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ S.card := by
  classical
  let F := H.deleteEdges (S : Set (Sym2 V))
  have hFcard : F.edgeFinset.card + S.card = H.edgeFinset.card := by
    rw [edgeFinset_deleteEdges_eq H S, Finset.card_sdiff_add_card_eq_card hSsub]
  have hFbip : ∃ A : Finset V, F.edgeFinset \ cutEdges F A = ∅ := by
    by_contra hnone
    push Not at hnone
    have hub := four_mul_edges_le_of_cliqueFree_three_not_bipartite F hSfree
      (fun A ↦ (hnone A).ne_empty)
    set n := Fintype.card V
    have h2ch := two_mul_choose_two n
    have h4m : n * (n - 1) + 2 ≤ 4 * H.edgeFinset.card := by omega
    have h4F : n * (n - 1) + 2 ≤ 4 * F.edgeFinset.card + 4 * S.card := by omega
    have hZ : ((n - 1 : ℕ) : ℤ) ^ 2 + 4 + 4 * (S.card : ℤ) <
        (n : ℤ) * ((n - 1 : ℕ) : ℤ) + 2 := by
      have h1 : 1 ≤ n := by omega
      have hlg : 4 * (S.card : ℤ) + 4 ≤ (n : ℤ) := by exact_mod_cast hlarge
      zify [h1]
      nlinarith
    have hnat : (n - 1) ^ 2 + 4 + 4 * S.card < n * (n - 1) + 2 := by exact_mod_cast hZ
    omega
  obtain ⟨A, hA⟩ := hFbip
  refine ⟨A, ?_⟩
  have hstep := mono_le_mono_deleteEdges_add_card H S A
  rw [hA, Finset.card_empty, zero_add] at hstep
  exact hstep

/-- **Large-`n` Transversal DBTL Theorem (`dbtl_of_transversal_and_large_n`):**
Whenever `n.choose 2 < 2 * |E(H)|`, `S ⊆ E(H)` is a triangle transversal with `S.card ≤ 2 * P.card`
for a triangle packing `P`, and `4 * S.card + 4 ≤ n` (e.g. `n ≥ 8|P| + 4`), `SatisfiesDBTL H` holds. -/
theorem dbtl_of_transversal_and_large_n {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset (Sym2 V)) (P : Finset (Finset V))
    (hSsub : S ⊆ H.edgeFinset)
    (hSfree : (H.deleteEdges (S : Set (Sym2 V))).CliqueFree 3)
    (hP : IsTrianglePacking H P)
    (hSP : S.card ≤ 2 * P.card)
    (hdense : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hlarge : 4 * S.card + 4 ≤ Fintype.card V) :
    SatisfiesDBTL H := by
  obtain ⟨A, hA⟩ := exists_cut_mono_le_transversal_of_large_n H S hSsub hSfree hdense hlarge
  exact ⟨A, P, hP, hA.trans hSP⟩

/-! ### Part 2: Exact `ν_3 ≤ 1` Structural Classification & Tuza's Conjecture (`ν_3 ≤ 1`) -/

/-- **Two-Triangle Sharing Lemma (`ν_3 ≤ 1`):**
If every triangle packing has size `≤ 1`, then any two triangles share at least two vertices. -/
private theorem two_le_card_inter_of_nu_le_one {V : Type*} [DecidableEq V]
    {H : SimpleGraph V}
    (hnu : ∀ T : Finset (Finset V), IsTrianglePacking H T → T.card ≤ 1)
    {t₁ t₂ : Finset V} (ht₁ : H.IsNClique 3 t₁) (ht₂ : H.IsNClique 3 t₂) :
    2 ≤ (t₁ ∩ t₂).card := by
  by_contra hlt
  have hle1 : (t₁ ∩ t₂).card ≤ 1 := by omega
  have hne : t₁ ≠ t₂ := by
    intro h; subst h
    rw [Finset.inter_self, ht₁.2] at hle1; omega
  have hpack : IsTrianglePacking H {t₁, t₂} := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hle1
      · rw [Finset.inter_comm]; exact hle1
      · exact (hab rfl).elim
  have hle := hnu {t₁, t₂} hpack
  rw [Finset.card_pair hne] at hle
  omega

/-- **Exact `ν_3(H) ≤ 1` Structure Theorem:**
Every finite simple graph `H` with `ν_3(H) ≤ 1` that contains at least one triangle EITHER:
1. has a single edge `e ∈ H.edgeFinset` hitting every triangle of `H` (a triangle book), OR
2. contains a `4`-clique `Q` such that every triangle of `H` is contained in `Q`. -/
theorem exists_single_edge_or_k4_of_nu_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hnu : ∀ T : Finset (Finset V), IsTrianglePacking H T → T.card ≤ 1)
    (htri : ¬ H.CliqueFree 3) :
    (∃ e ∈ H.edgeFinset, (H.deleteEdges ({e} : Set (Sym2 V))).CliqueFree 3) ∨
    (∃ Q : Finset V, H.IsNClique 4 Q ∧
      ∀ u v w : V, H.Adj u v → H.Adj u w → H.Adj v w → u ∈ Q ∧ v ∈ Q ∧ w ∈ Q) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_triangle_of_not_cliqueFree_three htri
  have hab_ne : a ≠ b := H.ne_of_adj hab
  have hac_ne : a ≠ c := H.ne_of_adj hac
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  by_cases hbook_ab : (H.deleteEdges ({s(a, b)} : Set (Sym2 V))).CliqueFree 3
  · exact Or.inl ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, hbook_ab⟩
  by_cases hbook_ac : (H.deleteEdges ({s(a, c)} : Set (Sym2 V))).CliqueFree 3
  · exact Or.inl ⟨s(a, c), SimpleGraph.mem_edgeFinset.mpr hac, hbook_ac⟩
  by_cases hbook_bc : (H.deleteEdges ({s(b, c)} : Set (Sym2 V))).CliqueFree 3
  · exact Or.inl ⟨s(b, c), SimpleGraph.mem_edgeFinset.mpr hbc, hbook_bc⟩
  -- Neither s(a,b), s(a,c), nor s(b,c) hits all triangles.
  -- Extract triangle T1 missing s(a, b) and triangle T2 missing s(a, c):
  obtain ⟨u₁, v₁, w₁, hu₁v₁, hu₁w₁, hv₁w₁⟩ := exists_triangle_of_not_cliqueFree_three hbook_ab
  rw [SimpleGraph.deleteEdges_adj] at hu₁v₁ hu₁w₁ hv₁w₁
  have hT1_H : H.IsNClique 3 {u₁, v₁, w₁} :=
    isNClique_three_triple hu₁v₁.1 hu₁w₁.1 hv₁w₁.1
  have hT1_nab : ¬ (a ∈ ({u₁, v₁, w₁} : Finset V) ∧ b ∈ ({u₁, v₁, w₁} : Finset V)) := by
    rintro ⟨ha1, hb1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
    rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl
    · exact hab_ne rfl
    · exact hu₁v₁.2 (Set.mem_singleton _)
    · exact hu₁w₁.2 (Set.mem_singleton _)
    · exact hu₁v₁.2 (by simp [Sym2.eq_swap])
    · exact hab_ne rfl
    · exact hv₁w₁.2 (Set.mem_singleton _)
    · exact hu₁w₁.2 (by simp [Sym2.eq_swap])
    · exact hv₁w₁.2 (by simp [Sym2.eq_swap])
    · exact hab_ne rfl
  have hT0_H : H.IsNClique 3 {a, b, c} := isNClique_three_triple hab hac hbc
  have hinter1 := two_le_card_inter_of_nu_le_one hnu hT0_H hT1_H
  -- Since {u1,v1,w1} ∩ {a,b,c} has size ≥ 2 and doesn't contain both a and b,
  -- it MUST contain c and one of a or b, plus a 4th vertex d ∉ {a, b, c}!
  have hc_in_T1 : c ∈ ({u₁, v₁, w₁} : Finset V) := by
    by_contra hnc
    have hsub : ({a, b, c} : Finset V) ∩ {u₁, v₁, w₁} ⊆ {a, b} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 ⊢
      rcases hx0 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnc hx1).elim
    have hle := Finset.card_le_card hsub
    have heq : ({a, b, c} : Finset V) ∩ {u₁, v₁, w₁} = {a, b} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab_ne]; exact hinter1)
    have ha1 : a ∈ ({u₁, v₁, w₁} : Finset V) :=
      (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self a {b})).2
    have hb1 : b ∈ ({u₁, v₁, w₁} : Finset V) :=
      (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    exact hT1_nab ⟨ha1, hb1⟩
  have hdiff1_ne : (({u₁, v₁, w₁} : Finset V) \ {a, b, c}).Nonempty := by
    by_contra hemp
    have hsub : ({u₁, v₁, w₁} : Finset V) ⊆ {a, b, c} :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have heq : ({u₁, v₁, w₁} : Finset V) = {a, b, c} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hT0_H.2, hT1_H.2])
    exact hT1_nab ⟨heq ▸ by simp, heq ▸ by simp⟩
  obtain ⟨d, hd_diff⟩ := hdiff1_ne
  obtain ⟨hd_T1, hd_not0⟩ := Finset.mem_sdiff.mp hd_diff
  have hda : d ≠ a := fun h ↦ hd_not0 (by simp [h])
  have hdb : d ≠ b := fun h ↦ hd_not0 (by simp [h])
  have hdc : d ≠ c := fun h ↦ hd_not0 (by simp [h])
  have hdc_adj : H.Adj d c := hT1_H.1 hd_T1 hc_in_T1 hdc
  -- Either a ∈ T1 or b ∈ T1 (since inter has size ≥ 2 and c ∈ inter)
  have hab_in_T1 : a ∈ ({u₁, v₁, w₁} : Finset V) ∨ b ∈ ({u₁, v₁, w₁} : Finset V) := by
    by_contra hnor
    push Not at hnor
    have hsub : ({a, b, c} : Finset V) ∩ {u₁, v₁, w₁} ⊆ {c} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 ⊢
      rcases hx0 with rfl | rfl | rfl
      · exact (hnor.1 hx1).elim
      · exact (hnor.2 hx1).elim
      · rfl
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c)
    omega
  -- Helper: once we have a K_4 on {a, b, c, d}, EVERY triangle of H lies in {a, b, c, d}!
  have finish_k4 : ∀ (x : V), H.Adj x a → H.Adj x b → H.Adj x c →
      ∃ Q : Finset V, H.IsNClique 4 Q ∧
        ∀ u v w : V, H.Adj u v → H.Adj u w → H.Adj v w → u ∈ Q ∧ v ∈ Q ∧ w ∈ Q := by
    intro x hxa hxb hxc
    let Q : Finset V := {a, b, c, x}
    have hxa_ne : x ≠ a := H.ne_of_adj hxa
    have hxb_ne : x ≠ b := H.ne_of_adj hxb
    have hxc_ne : x ≠ c := H.ne_of_adj hxc
    have hQ_clq : H.IsNClique 4 Q := by
      refine ⟨?_, ?_⟩
      · intro p hp q hq hpq
        simp only [Q, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact hab
        · exact hac
        · exact hxa.symm
        · exact hab.symm
        · exact (hpq rfl).elim
        · exact hbc
        · exact hxb.symm
        · exact hac.symm
        · exact hbc.symm
        · exact (hpq rfl).elim
        · exact hxc.symm
        · exact hxa
        · exact hxb
        · exact hxc
        · exact (hpq rfl).elim
      · dsimp only [Q]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxc_ne.symm]
        · simp [hbc_ne, hxb_ne.symm]
        · simp [hab_ne, hac_ne, hxa_ne.symm]
    refine ⟨Q, hQ_clq, ?_⟩
    intro u v w huv huw hvw
    have hT : H.IsNClique 3 {u, v, w} := isNClique_three_triple huv huw hvw
    have hsubQ : ({u, v, w} : Finset V) ⊆ Q := by
      by_contra hnsub
      obtain ⟨y, hyT, hyQ⟩ := Finset.not_subset.mp hnsub
      -- {u,v,w} ∩ Q has at most 2 elements (since y ∈ {u,v,w} \ Q), so Q \ {u,v,w} has ≥ 2 elements!
      have hinter_le2 : (({u, v, w} : Finset V) ∩ Q).card ≤ 2 := by
        have hsub : ({u, v, w} : Finset V) ∩ Q ⊆ ({u, v, w} : Finset V).erase y := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hzT, hzQ⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ hyQ (h ▸ hzQ), hzT⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hyT, hT.2] at this
        exact this
      have hdiff_ge2 : 2 ≤ (Q \ {u, v, w}).card := by
        have h1 := Finset.card_sdiff_add_card_inter Q {u, v, w}
        rw [Finset.inter_comm] at h1
        rw [hQ_clq.2] at h1
        omega
      -- Pick 2 distinct vertices p, q ∈ Q \ {u, v, w} and 1 more vertex r ∈ Q \ {p, q}
      obtain ⟨P2, hP2sub, hP2card⟩ := Finset.exists_subset_card_eq hdiff_ge2
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hP2card
      have hpQ : p ∈ Q := (Finset.mem_sdiff.mp (hP2sub (by simp))).1
      have hqQ : q ∈ Q := (Finset.mem_sdiff.mp (hP2sub (by simp))).1
      have hpT : p ∉ ({u, v, w} : Finset V) := (Finset.mem_sdiff.mp (hP2sub (by simp))).2
      have hqT : q ∉ ({u, v, w} : Finset V) := (Finset.mem_sdiff.mp (hP2sub (by simp))).2
      have hrem_pos : 0 < (Q \ {p, q}).card := by
        have hsub2 : ({p, q} : Finset V) ⊆ Q := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub2, hQ_clq.2, Finset.card_pair hpq]; omega
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hrem_pos
      obtain ⟨hrQ, hr_npq⟩ := Finset.mem_sdiff.mp hr
      have hrp : r ≠ p := fun h ↦ hr_npq (by simp [h])
      have hrq : r ≠ q := fun h ↦ hr_npq (by simp [h])
      have hTpqr : H.IsNClique 3 {p, q, r} := isNClique_three_triple
        (hQ_clq.1 hpQ hqQ hpq) (hQ_clq.1 hpQ hrQ hrp.symm) (hQ_clq.1 hqQ hrQ hrq.symm)
      -- {p, q, r} ∩ {u, v, w} ⊆ {r} has cardinality ≤ 1, contradicting ν_3 ≤ 1!
      have hinter_le1 : (({p, q, r} : Finset V) ∩ {u, v, w}).card ≤ 1 := by
        have hsub : ({p, q, r} : Finset V) ∩ {u, v, w} ⊆ {r} := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
          rcases hz1 with rfl | rfl | rfl
          · exact (hpT hz2).elim
          · exact (hqT hz2).elim
          · rfl
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton r)
      have hge2 := two_le_card_inter_of_nu_le_one hnu hTpqr hT
      omega
    exact ⟨hsubQ (by simp), hsubQ (by simp), hsubQ (by simp)⟩
  -- Now finish both symmetric branches (a ∈ T1 vs b ∈ T1):
  rcases hab_in_T1 with ha_T1 | hb_T1
  · -- T1 = {a, c, d}; now use triangle T2 missing s(a, c)!
    have hda_adj : H.Adj d a := hT1_H.1 hd_T1 ha_T1 hda
    have hT1_eq : ({u₁, v₁, w₁} : Finset V) = {a, c, d} := by
      have hsub : ({a, c, d} : Finset V) ⊆ {u₁, v₁, w₁} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hT1_H.2, (isNClique_three_triple hac hda_adj.symm hdc_adj.symm).2])).symm
    obtain ⟨u₂, v₂, w₂, hu₂v₂, hu₂w₂, hv₂w₂⟩ := exists_triangle_of_not_cliqueFree_three hbook_ac
    rw [SimpleGraph.deleteEdges_adj] at hu₂v₂ hu₂w₂ hv₂w₂
    have hT2_H : H.IsNClique 3 {u₂, v₂, w₂} := isNClique_three_triple hu₂v₂.1 hu₂w₂.1 hv₂w₂.1
    have hT2_nac : ¬ (a ∈ ({u₂, v₂, w₂} : Finset V) ∧ c ∈ ({u₂, v₂, w₂} : Finset V)) := by
      rintro ⟨ha2, hc2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hc2
      rcases ha2 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
      · exact hac_ne rfl
      · exact hu₂v₂.2 (Set.mem_singleton _)
      · exact hu₂w₂.2 (Set.mem_singleton _)
      · exact hu₂v₂.2 (by simp [Sym2.eq_swap])
      · exact hac_ne rfl
      · exact hv₂w₂.2 (Set.mem_singleton _)
      · exact hu₂w₂.2 (by simp [Sym2.eq_swap])
      · exact hv₂w₂.2 (by simp [Sym2.eq_swap])
      · exact hac_ne rfl
    -- T2 intersects {a, b, c} in ≥ 2 (missing {a,c}) => b ∈ T2!
    have hb_T2 : b ∈ ({u₂, v₂, w₂} : Finset V) := by
      have hge := two_le_card_inter_of_nu_le_one hnu hT0_H hT2_H
      by_contra hnb
      have hsub : ({a, b, c} : Finset V) ∩ {u₂, v₂, w₂} ⊆ {a, c} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hz0, hz2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz0 ⊢
        rcases hz0 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hnb hz2).elim
        · exact Or.inr rfl
      have heq : ({a, b, c} : Finset V) ∩ {u₂, v₂, w₂} = {a, c} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hac_ne]; exact hge)
      exact hT2_nac ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self a {c})).2,
        (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2⟩
    -- T2 intersects T1 = {a, c, d} in ≥ 2 (missing {a,c}) => d ∈ T2!
    have hd_T2 : d ∈ ({u₂, v₂, w₂} : Finset V) := by
      have hge := two_le_card_inter_of_nu_le_one hnu hT1_H hT2_H
      rw [hT1_eq] at hge
      by_contra hnd
      have hsub : ({a, c, d} : Finset V) ∩ {u₂, v₂, w₂} ⊆ {a, c} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
        rcases hz1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnd hz2).elim
      have heq : ({a, c, d} : Finset V) ∩ {u₂, v₂, w₂} = {a, c} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hac_ne]; exact hge)
      exact hT2_nac ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self a {c})).2,
        (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2⟩
    have hdb_adj : H.Adj d b := hT2_H.1 hd_T2 hb_T2 hdb
    exact Or.inr (finish_k4 d hda_adj hdb_adj hdc_adj)
  · -- T1 = {b, c, d}; now use triangle T2 missing s(b, c)!
    have hdb_adj : H.Adj d b := hT1_H.1 hd_T1 hb_T1 hdb
    have hT1_eq : ({u₁, v₁, w₁} : Finset V) = {b, c, d} := by
      have hsub : ({b, c, d} : Finset V) ⊆ {u₁, v₁, w₁} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [hT1_H.2, (isNClique_three_triple hbc hdb_adj.symm hdc_adj.symm).2])).symm
    obtain ⟨u₂, v₂, w₂, hu₂v₂, hu₂w₂, hv₂w₂⟩ := exists_triangle_of_not_cliqueFree_three hbook_bc
    rw [SimpleGraph.deleteEdges_adj] at hu₂v₂ hu₂w₂ hv₂w₂
    have hT2_H : H.IsNClique 3 {u₂, v₂, w₂} := isNClique_three_triple hu₂v₂.1 hu₂w₂.1 hv₂w₂.1
    have hT2_nbc : ¬ (b ∈ ({u₂, v₂, w₂} : Finset V) ∧ c ∈ ({u₂, v₂, w₂} : Finset V)) := by
      rintro ⟨hb2, hc2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb2 hc2
      rcases hb2 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
      · exact hbc_ne rfl
      · exact hu₂v₂.2 (Set.mem_singleton _)
      · exact hu₂w₂.2 (Set.mem_singleton _)
      · exact hu₂v₂.2 (by simp [Sym2.eq_swap])
      · exact hbc_ne rfl
      · exact hv₂w₂.2 (Set.mem_singleton _)
      · exact hu₂w₂.2 (by simp [Sym2.eq_swap])
      · exact hv₂w₂.2 (by simp [Sym2.eq_swap])
      · exact hbc_ne rfl
    have ha_T2 : a ∈ ({u₂, v₂, w₂} : Finset V) := by
      have hge := two_le_card_inter_of_nu_le_one hnu hT0_H hT2_H
      by_contra hna
      have hsub : ({a, b, c} : Finset V) ∩ {u₂, v₂, w₂} ⊆ {b, c} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hz0, hz2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz0 ⊢
        rcases hz0 with rfl | rfl | rfl
        · exact (hna hz2).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      have heq : ({a, b, c} : Finset V) ∩ {u₂, v₂, w₂} = {b, c} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbc_ne]; exact hge)
      exact hT2_nbc ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self b {c})).2,
        (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2⟩
    have hd_T2 : d ∈ ({u₂, v₂, w₂} : Finset V) := by
      have hge := two_le_card_inter_of_nu_le_one hnu hT1_H hT2_H
      rw [hT1_eq] at hge
      by_contra hnd
      have hsub : ({b, c, d} : Finset V) ∩ {u₂, v₂, w₂} ⊆ {b, c} := by
        intro z hz; rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
        rcases hz1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnd hz2).elim
      have heq : ({b, c, d} : Finset V) ∩ {u₂, v₂, w₂} = {b, c} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbc_ne]; exact hge)
      exact hT2_nbc ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self b {c})).2,
        (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2⟩
    have hda_adj : H.Adj d a := hT2_H.1 hd_T2 ha_T2 hda
    exact Or.inr (finish_k4 d hda_adj hdb_adj hdc_adj)

/-- **Tuza's Conjecture for `ν_3(G) ≤ 1` (`CanBeMadeTriangleFree G 2`):**
Unconditional pure-kernel proof for every finite simple graph `G` with `ν_3(G) ≤ 1`. -/
theorem canBeMadeTriangleFree_two_of_nu_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (hnu : ∀ T : Finset (Finset V), IsTrianglePacking G T → T.card ≤ 1) :
    CanBeMadeTriangleFree G 2 := by
  classical
  by_cases hfree : G.CliqueFree 3
  · exact ⟨∅, by simp, by simp, by simpa using hfree⟩
  · rcases exists_single_edge_or_k4_of_nu_le_one G hnu hfree with
      ⟨e, he, hdel⟩ | ⟨Q, hQ, hQall⟩
    · refine ⟨{e}, ?_, by simp, ?_⟩
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_singleton] at hx
        exact hx ▸ SimpleGraph.mem_edgeFinset.mp he
      · simpa using hdel
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hQ.2
      let S : Finset (Sym2 V) := {s(a, b), s(c, d)}
      refine ⟨S, ?_, ?_, ?_⟩
      · intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hQ.1 (by simp) (by simp) hab
        · exact hQ.1 (by simp) (by simp) hcd
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · by_contra hnt
        obtain ⟨u, v, w, huv, huw, hvw⟩ := exists_triangle_of_not_cliqueFree_three hnt
        obtain ⟨huQ, hvQ, hwQ⟩ := hQall u v w huv.1 huw.1 hvw.1
        have huv_ne : u ≠ v := G.ne_of_adj huv.1
        have huw_ne : u ≠ w := G.ne_of_adj huw.1
        have hvw_ne : v ≠ w := G.ne_of_adj hvw.1
        have hnotS : ∀ x y : V, (G.deleteEdges (S : Set (Sym2 V))).Adj x y →
            s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(c, d) := by
          intro x y hxy
          have hns : s(x, y) ∉ (S : Set (Sym2 V)) := (SimpleGraph.deleteEdges_adj.mp hxy).2
          simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or] at hns
          exact hns
        -- Every 3-subset of {a, b, c, d} contains either {a, b} or {c, d}!
        have hhit : (a ∈ ({u, v, w} : Finset V) ∧ b ∈ ({u, v, w} : Finset V)) ∨
            (c ∈ ({u, v, w} : Finset V) ∧ d ∈ ({u, v, w} : Finset V)) := by
          by_contra hnone
          push Not at hnone
          have hcard3 : ({u, v, w} : Finset V).card = 3 := (isNClique_three_triple huv.1 huw.1 hvw.1).2
          have hsub : ({u, v, w} : Finset V) ⊆ {a, b, c, d} := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hdiff1 : (({a, b, c, d} : Finset V) \ {u, v, w}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hQ.2, hcard3]
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff1
          have hmem : ∀ p ∈ ({a, b, c, d} : Finset V), p ≠ z → p ∈ ({u, v, w} : Finset V) := by
            intro p hp hpz
            by_contra hpT
            have : p ∈ ({a, b, c, d} : Finset V) \ {u, v, w} := Finset.mem_sdiff.mpr ⟨hp, hpT⟩
            rw [hz, Finset.mem_singleton] at this
            exact hpz this
          by_cases hza : z = a
          · subst hza
            exact hnone.2 (hmem c (by simp) hac.symm) (hmem d (by simp) had.symm)
          · by_cases hzb : z = b
            · subst hzb
              exact hnone.2 (hmem c (by simp) hbc.symm) (hmem d (by simp) hbd.symm)
            · exact hnone.1 (hmem a (by simp) (Ne.symm hza)) (hmem b (by simp) (Ne.symm hzb))
        rcases hhit with ⟨haT, hbT⟩ | ⟨hcT, hdT⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at haT hbT
          rcases haT with rfl | rfl | rfl <;> rcases hbT with rfl | rfl | rfl
          · exact hab rfl
          · exact (hnotS _ _ huv).1 rfl
          · exact (hnotS _ _ huw).1 rfl
          · exact (hnotS _ _ huv).1 Sym2.eq_swap
          · exact hab rfl
          · exact (hnotS _ _ hvw).1 rfl
          · exact (hnotS _ _ huw).1 Sym2.eq_swap
          · exact (hnotS _ _ hvw).1 Sym2.eq_swap
          · exact hab rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hcT hdT
          rcases hcT with rfl | rfl | rfl <;> rcases hdT with rfl | rfl | rfl
          · exact hcd rfl
          · exact (hnotS _ _ huv).2 rfl
          · exact (hnotS _ _ huw).2 rfl
          · exact (hnotS _ _ huv).2 Sym2.eq_swap
          · exact hcd rfl
          · exact (hnotS _ _ hvw).2 rfl
          · exact (hnotS _ _ huw).2 Sym2.eq_swap
          · exact (hnotS _ _ hvw).2 Sym2.eq_swap
          · exact hcd rfl

/-- **Exact Spec-Parity Theorem (`erdos_167_nu_le_one : erdos_167_nu_le_stmt 1`):**
Tuza's conjecture holds unconditionally for all finite graphs with `ν_3(G) ≤ 1`. -/
theorem erdos_167_nu_le_one : erdos_167_nu_le_stmt 1 :=
  fun _ _ _ G hnu ↦ canBeMadeTriangleFree_two_of_nu_le_one G hnu

/-! ### Part 3: Small-Order Triangle-Free Cut Lemma (`|mono| ≤ 1` for `n ≤ 7`) -/

private theorem card_mono_of_indep_le_card_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (A : Finset V)
    (hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ F.Adj u v)
    (R : Finset V) (hR : ∀ u v : V, F.Adj u v → u ∉ A → v ∉ A → u ∈ R ∧ v ∈ R) :
    (F.edgeFinset \ cutEdges F A).card ≤ R.card.choose 2 := by
  classical
  let pairs : Finset (Finset V) := R.powersetCard 2
  have hinj : Set.InjOn (fun e : Sym2 V ↦ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e))
      ↑(F.edgeFinset \ cutEdges F A) := by
    intro e₁ he₁ e₂ he₂ heq
    cases e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      cases e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        dsimp only at heq
        have h1 : (Finset.univ : Finset V).filter (fun x ↦ x ∈ s(u₁, v₁)) = {u₁, v₁} := by
          ext x; simp [Sym2.mem_iff]
        have h2 : (Finset.univ : Finset V).filter (fun x ↦ x ∈ s(u₂, v₂)) = {u₂, v₂} := by
          ext x; simp [Sym2.mem_iff]
        rw [h1, h2] at heq
        have hu1 : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_self u₁ {v₁}
        have hv1 : v₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
        have hne1 : u₁ ≠ v₁ := F.ne_of_adj ((mem_monoEdges_mk_iff F A).mp (Finset.mem_coe.mp he₁)).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · exact (hne1 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hne1 rfl).elim
  have hmaps : (F.edgeFinset \ cutEdges F A).image
      (fun e : Sym2 V ↦ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e)) ⊆ pairs := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    cases e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩ := (mem_monoEdges_mk_iff F A).mp he
      · exact (hA_indep u huA v hvA huv).elim
      · obtain ⟨huR, hvR⟩ := hR u v huv huNA hvNA
        have hpair : (Finset.univ : Finset V).filter (fun x ↦ x ∈ s(u, v)) = {u, v} := by
          ext x; simp [Sym2.mem_iff]
        rw [hpair]
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (F.ne_of_adj huv)⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
  calc
    (F.edgeFinset \ cutEdges F A).card
        = ((F.edgeFinset \ cutEdges F A).image
            (fun e : Sym2 V ↦ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e))).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ pairs.card := Finset.card_le_card hmaps
    _ = R.card.choose 2 := Finset.card_powersetCard 2 R

/-- **Small-Order Triangle-Free Cut Lemma:**
Every triangle-free graph `F` on `n` vertices with either `n ≤ 5`, or `n = 6` and `7 ≤ |E(F)|`,
or `n = 7` and `10 ≤ |E(F)|`, has a bipartition `A` with at most `1` monochromatic edge. -/
theorem exists_cut_mono_le_one_of_cliqueFree_three_small {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hfree : F.CliqueFree 3)
    (hsmall : Fintype.card V ≤ 5 ∨
      (Fintype.card V = 6 ∧ 7 ≤ F.edgeFinset.card) ∨
      (Fintype.card V = 7 ∧ 10 ≤ F.edgeFinset.card)) :
    ∃ A : Finset V, (F.edgeFinset \ cutEdges F A).card ≤ 1 := by
  classical
  by_cases hV0 : Fintype.card V = 0
  · refine ⟨∅, ?_⟩
    have he0 : F.edgeFinset = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      cases e using Sym2.ind with
      | _ u _ => intro _; have := Fintype.card_pos_iff.mpr ⟨u⟩; omega
    simp [he0]
  have hVne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ F.degree v) hVne
  set Δ := F.degree v₀
  let A : Finset V := F.neighborFinset v₀
  let B' : Finset V := (Finset.univ \ A).erase v₀
  have hA_card : A.card = Δ := SimpleGraph.card_neighborFinset_eq_degree F v₀
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ F.Adj u v := fun u hu v hv huv ↦
    not_cliqueFree_three_of_adj ((SimpleGraph.mem_neighborFinset F v₀ u).mp hu)
      ((SimpleGraph.mem_neighborFinset F v₀ v).mp hv) huv hfree
  have hv₀_notA : v₀ ∉ A := by simp [A]
  have hv₀_B : v₀ ∈ (Finset.univ : Finset V) \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀_notA⟩
  have hB'_card : B'.card = Fintype.card V - Δ - 1 := by
    dsimp only [B']
    rw [Finset.card_erase_of_mem hv₀_B, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, hA_card]
  have hB'_edges : ∀ u v : V, F.Adj u v → u ∉ A → v ∉ A → u ∈ B' ∧ v ∈ B' := by
    intro u v huv huNA hvNA
    have huv₀ : u ≠ v₀ := fun h ↦ by subst h; exact hvNA ((SimpleGraph.mem_neighborFinset F u v).mpr huv)
    have hvv₀ : v ≠ v₀ := fun h ↦ by subst h; exact huNA ((SimpleGraph.mem_neighborFinset F v u).mpr huv.symm)
    exact ⟨Finset.mem_erase.mpr ⟨huv₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huNA⟩⟩,
      Finset.mem_erase.mpr ⟨hvv₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNA⟩⟩⟩
  have hmono_le_B' : (F.edgeFinset \ cutEdges F A).card ≤ B'.card.choose 2 :=
    card_mono_of_indep_le_card_choose_two F A hA_indep B' hB'_edges
  have hhand : 2 * F.edgeFinset.card ≤ Fintype.card V * Δ := by
    calc
      2 * F.edgeFinset.card = ∑ v : V, F.degree v := F.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ ↦ hv₀ v (Finset.mem_univ v)
      _ = Fintype.card V * Δ := by simp
  by_cases hB'_le2 : B'.card ≤ 2
  · refine ⟨A, hmono_le_B'.trans ?_⟩
    have : B'.card = 0 ∨ B'.card = 1 ∨ B'.card = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> norm_num
  · -- B'.card ≥ 3: handle the remaining tiny cases!
    rcases hsmall with hn5 | ⟨hn6, hm6⟩ | ⟨hn7, hm7⟩
    · -- n ≤ 5 and n - Δ - 1 ≥ 3 => Δ ≤ 1 => |E(F)| ≤ 2!
      have hΔ_le1 : Δ ≤ 1 := by omega
      have hm_le2 : F.edgeFinset.card ≤ 2 := by
        have : 2 * F.edgeFinset.card ≤ 5 * 1 := hhand.trans (Nat.mul_le_mul hn5 hΔ_le1)
        omega
      by_cases hm0 : F.edgeFinset.card ≤ 1
      · refine ⟨∅, (Finset.card_le_card Finset.sdiff_subset).trans hm0⟩
      · -- |E(F)| = 2: pick one edge s(u, v) and put {u} on side A; s(u,v) crosses, leaving ≤ 1 mono edge!
        have hmpos : 0 < F.edgeFinset.card := by omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hmpos
        cases e using Sym2.ind with
        | _ u v =>
          have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          have hcut_pos : 1 ≤ (cutEdges F {u}).card :=
            Finset.card_pos.mpr ⟨s(u, v), (mem_cutEdges_mk_iff F {u}).mpr
              ⟨huv, Or.inl ⟨Finset.mem_singleton_self u, by simp [(F.ne_of_adj huv).symm]⟩⟩⟩
          have hcut_sub : cutEdges F {u} ⊆ F.edgeFinset := Finset.filter_subset _ _
          have hsum := Finset.card_sdiff_add_card_eq_card hcut_sub
          refine ⟨{u}, by omega⟩
    · -- n = 6, |E(F)| ≥ 7 => 14 ≤ 6 * Δ => Δ ≥ 3 => B'.card = 6 - Δ - 1 ≤ 2, contradiction!
      rw [hn6] at hhand
      have : 14 ≤ 6 * Δ := by omega
      omega
    · -- n = 7, |E(F)| ≥ 10 => 20 ≤ 7 * Δ => Δ ≥ 3; since B'.card ≥ 3, Δ = 3 and B'.card = 3!
      rw [hn7] at hhand
      have hΔ_eq3 : Δ = 3 := by omega
      have hB'3 : B'.card = 3 := by omega
      by_cases hmono1 : (F.edgeFinset \ cutEdges F A).card ≤ 1
      · exact ⟨A, hmono1⟩
      · -- |E(F[B'])| ≥ 2 on 3 vertices with F triangle-free => B' = {x, y, z} is a path x - y - z!
        obtain ⟨x, y, z, hxy, hxz, hyz, hB'eq⟩ := Finset.card_eq_three.mp hB'3
        have hsub_B' : F.edgeFinset \ cutEdges F A ⊆ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 V)) := by
          intro e he
          cases e using Sym2.ind with
          | _ u v =>
            obtain ⟨huv, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩ := (mem_monoEdges_mk_iff F A).mp he
            · exact (hA_indep u huA v hvA huv).elim
            · obtain ⟨huB', hvB'⟩ := hB'_edges u v huv huNA hvNA
              rw [hB'eq] at huB' hvB'
              have hne : u ≠ v := F.ne_of_adj huv
              simp only [Finset.mem_insert, Finset.mem_singleton] at huB' hvB' ⊢
              rcases huB' with rfl | rfl | rfl <;> rcases hvB' with rfl | rfl | rfl
              · exact (hne rfl).elim
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl Sym2.eq_swap
              · exact (hne rfl).elim
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl Sym2.eq_swap)
              · exact Or.inr (Or.inr Sym2.eq_swap)
              · exact (hne rfl).elim
        -- At least 2 of the 3 pairs {x,y}, {x,z}, {y,z} are edges (and not all 3 since F is triangle-free!)
        -- Hence there is a middle vertex `m ∈ {x, y, z}` adjacent to BOTH other vertices `p, q` of B'!
        have hex_path : ∃ m p q : V,
            m ∈ B' ∧ p ∈ B' ∧ q ∈ B' ∧ p ≠ q ∧ m ≠ p ∧ m ≠ q ∧
            F.Adj m p ∧ F.Adj m q ∧ ¬ F.Adj p q := by
          have hadj_or : (F.Adj x y ∧ F.Adj x z) ∨ (F.Adj y x ∧ F.Adj y z) ∨ (F.Adj z x ∧ F.Adj z y) := by
            by_contra hnone
            push Not at hnone
            have hle1 : (F.edgeFinset \ cutEdges F A).card ≤ 1 := by
              by_cases h1 : F.Adj x y
              · have h2 : ¬ F.Adj x z := hnone.1 h1
                have h3 : ¬ F.Adj y z := hnone.2.1 h1.symm
                have hsub1 : F.edgeFinset \ cutEdges F A ⊆ {s(x, y)} := by
                  intro e he
                  have hm := hsub_B' he
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | rfl | rfl
                  · rfl
                  · exact (h2 ((mem_monoEdges_mk_iff F A).mp he).1).elim
                  · exact (h3 ((mem_monoEdges_mk_iff F A).mp he).1).elim
                exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
              · by_cases h2 : F.Adj x z
                · have h3 : ¬ F.Adj y z := fun h ↦ hnone.2.2 h2.symm h.symm
                  have hsub1 : F.edgeFinset \ cutEdges F A ⊆ {s(x, z)} := by
                    intro e he
                    have hm := hsub_B' he
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                    rcases hm with rfl | rfl | rfl
                    · exact (h1 ((mem_monoEdges_mk_iff F A).mp he).1).elim
                    · rfl
                    · exact (h3 ((mem_monoEdges_mk_iff F A).mp he).1).elim
                  exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
                · have hsub1 : F.edgeFinset \ cutEdges F A ⊆ {s(y, z)} := by
                    intro e he
                    have hm := hsub_B' he
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                    rcases hm with rfl | rfl | rfl
                    · exact (h1 ((mem_monoEdges_mk_iff F A).mp he).1).elim
                    · exact (h2 ((mem_monoEdges_mk_iff F A).mp he).1).elim
                    · rfl
                  exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
            exact hmono1 hle1
          rcases hadj_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨x, y, z, hB'eq ▸ by simp, hB'eq ▸ by simp, hB'eq ▸ by simp,
              hyz, hxy, hxz, h1, h2, fun h ↦ not_cliqueFree_three_of_adj h1 h2 h hfree⟩
          · exact ⟨y, x, z, hB'eq ▸ by simp, hB'eq ▸ by simp, hB'eq ▸ by simp,
              hxz, hxy.symm, hyz, h1, h2, fun h ↦ not_cliqueFree_three_of_adj h1 h2 h hfree⟩
          · exact ⟨z, x, y, hB'eq ▸ by simp, hB'eq ▸ by simp, hB'eq ▸ by simp,
              hxy, hxz.symm, hyz.symm, h1, h2, fun h ↦ not_cliqueFree_three_of_adj h1 h2 h hfree⟩
        obtain ⟨m, p, q, hmB', hpB', hqB', hpq, hmp, hmq, hadj_mp, hadj_mq, hnadj_pq⟩ := hex_path
        -- Cut A' := {p, q, v₀}: ZERO edges inside A', and at most deg(m) - 2 ≤ 1 edge inside V \ A' = A ∪ {m}!
        let A' : Finset V := {p, q, v₀}
        refine ⟨A', ?_⟩
        have hB'_eq_mpq : B' = {m, p, q} := by
          have hsub : ({m, p, q} : Finset V) ⊆ B' := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hc3 : ({m, p, q} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hpq]
            · simp [hmp, hmq]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hp_notA : p ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpB').2).2
        have hq_notA : q ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hqB').2).2
        have hm_notA : m ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hmB').2).2
        have hA'_indep : ∀ u ∈ A', ∀ v ∈ A', ¬ F.Adj u v := by
          intro u hu v hv huv
          simp only [A', Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
          · rw [hu, hv] at huv; exact F.loopless.irrefl _ huv
          · rw [hu, hv] at huv; exact hnadj_pq huv
          · rw [hu, hv] at huv; exact hp_notA ((SimpleGraph.mem_neighborFinset F v₀ p).mpr huv.symm)
          · rw [hu, hv] at huv; exact hnadj_pq huv.symm
          · rw [hu, hv] at huv; exact F.loopless.irrefl _ huv
          · rw [hu, hv] at huv; exact hq_notA ((SimpleGraph.mem_neighborFinset F v₀ q).mpr huv.symm)
          · rw [hu, hv] at huv; exact hp_notA ((SimpleGraph.mem_neighborFinset F v₀ p).mpr huv)
          · rw [hu, hv] at huv; exact hq_notA ((SimpleGraph.mem_neighborFinset F v₀ q).mpr huv)
          · rw [hu, hv] at huv; exact F.loopless.irrefl _ huv
        -- Every vertex not in A' belongs to A ∪ {m}!
        have hcomp_sub : ∀ u : V, u ∉ A' → u ∈ A ∨ u = m := by
          intro u hu
          by_cases huA : u ∈ A
          · exact Or.inl huA
          · have hu_ne_v₀ : u ≠ v₀ := fun h ↦ hu (by simp [A', h])
            have huB' : u ∈ B' := Finset.mem_erase.mpr ⟨hu_ne_v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩⟩
            rw [hB'_eq_mpq] at huB'
            simp only [Finset.mem_insert, Finset.mem_singleton] at huB'
            rcases huB' with h | h | h
            · exact Or.inr h
            · exact (hu (by simp [A', h])).elim
            · exact (hu (by simp [A', h])).elim
        -- Every monochromatic edge for A' is incident to m and some vertex in N(m) ∩ A!
        have hmono_sub : F.edgeFinset \ cutEdges F A' ⊆
            (F.neighborFinset m ∩ A).image (fun w ↦ s(m, w)) := by
          intro e he
          cases e using Sym2.ind with
          | _ u v =>
            obtain ⟨huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := (mem_monoEdges_mk_iff F A').mp he
            · exact (hA'_indep u hu v hv huv).elim
            · rcases hcomp_sub u hu with huA | huM <;> rcases hcomp_sub v hv with hvA | hvM
              · exact (hA_indep u huA v hvA huv).elim
              · rw [hvM] at huv ⊢
                exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset F m u).mpr huv.symm, huA⟩, Sym2.eq_swap⟩
              · rw [huM] at huv ⊢
                exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset F m v).mpr huv, hvA⟩, rfl⟩
              · rw [huM, hvM] at huv; exact (F.loopless.irrefl m huv).elim
        -- |N(m) ∩ A| ≤ deg(m) - 2 ≤ 3 - 2 = 1 since {p, q} ⊆ N(m) \ A!
        have hpq_sub : ({p, q} : Finset V) ⊆ F.neighborFinset m \ A := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw
          · rw [hw]; exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset F m p).mpr hadj_mp, hp_notA⟩
          · rw [hw]; exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset F m q).mpr hadj_mq, hq_notA⟩
        have hdiff_ge2 : 2 ≤ (F.neighborFinset m \ A).card := by
          have := Finset.card_le_card hpq_sub
          rw [Finset.card_pair hpq] at this
          exact this
        have hsplit := Finset.card_sdiff_add_card_inter (F.neighborFinset m) A
        have hdegm : (F.neighborFinset m).card ≤ 3 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact (hv₀ m (Finset.mem_univ m)).trans_eq hΔ_eq3
        have hinter_le1 : (F.neighborFinset m ∩ A).card ≤ 1 := by omega
        exact (Finset.card_le_card hmono_sub).trans (Finset.card_image_le.trans hinter_le1)

/-! ### Part 4: Unconditional Integral DBTL for `ν_3(H) ≤ 1` Across ALL Orders `n : ℕ` -/

/-- Helper: given a `4`-clique `Q` and a bipartition `(R₁, R₂)` of `R = V \ Q` whose
neighborhoods into `Q` are disjoint and each of cardinality `≤ 2`, there is a cut `A`
with at most `2` monochromatic edges! -/
private theorem exists_cut_le_two_of_k4_split {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (Q R₁ R₂ : Finset V)
    (hQcard : Q.card = 4)
    (_hR1_disj : Disjoint R₁ Q) (_hR2_disj : Disjoint R₂ Q) (_hR12_disj : Disjoint R₁ R₂)
    (hcover : ∀ v : V, v ∈ Q ∨ v ∈ R₁ ∨ v ∈ R₂)
    (hR1_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ H.Adj u v)
    (hR2_indep : ∀ u ∈ R₂, ∀ v ∈ R₂, ¬ H.Adj u v)
    (hS1_le2 : (R₂.biUnion (fun v ↦ H.neighborFinset v ∩ Q)).card ≤ 2)
    (hS2_le2 : (R₁.biUnion (fun v ↦ H.neighborFinset v ∩ Q)).card ≤ 2)
    (hS_disj : Disjoint (R₂.biUnion (fun v ↦ H.neighborFinset v ∩ Q))
                        (R₁.biUnion (fun v ↦ H.neighborFinset v ∩ Q))) :
    ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ 2 := by
  classical
  let S₁ := R₂.biUnion (fun v ↦ H.neighborFinset v ∩ Q)
  let S₂ := R₁.biUnion (fun v ↦ H.neighborFinset v ∩ Q)
  have hS1Q : S₁ ⊆ Q := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
  have hS2Q : S₂ ⊆ Q := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
  have hS12Q : S₁ ∪ S₂ ⊆ Q := Finset.union_subset hS1Q hS2Q
  have hS1_le : S₁.card ≤ 2 := hS1_le2
  have hS2_le : S₂.card ≤ 2 := hS2_le2
  have hS_disj' : Disjoint S₁ S₂ := hS_disj
  have hrem_card : 2 - S₁.card ≤ (Q \ (S₁ ∪ S₂)).card := by
    rw [Finset.card_sdiff_of_subset hS12Q, Finset.card_union_of_disjoint hS_disj', hQcard]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem_card
  let Q₁ : Finset V := S₁ ∪ T
  let Q₂ : Finset V := Q \ Q₁
  have hdisj_S1T : Disjoint S₁ T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    exact (Finset.mem_sdiff.mp (hTsub hxT)).2 (Finset.mem_union_left _ hxS)
  have hQ1Q : Q₁ ⊆ Q := Finset.union_subset hS1Q (hTsub.trans Finset.sdiff_subset)
  have hQ1_card : Q₁.card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj_S1T, hTcard]; omega
  have hQ2_card : Q₂.card = 2 := by
    rw [Finset.card_sdiff_of_subset hQ1Q, hQcard, hQ1_card]
  have hS2_sub_Q2 : S₂ ⊆ Q₂ := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hS2Q hx, fun hxQ1 ↦ ?_⟩
    rcases Finset.mem_union.mp hxQ1 with hxS1 | hxT
    · exact Finset.disjoint_left.mp hS_disj hxS1 hx
    · exact (Finset.mem_sdiff.mp (hTsub hxT)).2 (Finset.mem_union_right _ hx)
  -- Define cut A := R₁ ∪ Q₁!
  let A : Finset V := R₁ ∪ Q₁
  refine ⟨A, ?_⟩
  obtain ⟨a₁, a₂, _, hQ1eq⟩ := Finset.card_eq_two.mp hQ1_card
  obtain ⟨b₁, b₂, _, hQ2eq⟩ := Finset.card_eq_two.mp hQ2_card
  have hmono_sub : H.edgeFinset \ cutEdges H A ⊆ {s(a₁, a₂), s(b₁, b₂)} := by
    intro e he
    cases e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, ⟨huA, hvA⟩ | ⟨huNA, hvNA⟩⟩ := (mem_monoEdges_mk_iff H A).mp he
      · rcases Finset.mem_union.mp huA with huR1 | huQ1 <;>
        rcases Finset.mem_union.mp hvA with hvR1 | hvQ1
        · exact (hR1_indep u huR1 v hvR1 huv).elim
        · have hvS2 : v ∈ S₂ := Finset.mem_biUnion.mpr
            ⟨u, huR1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H u v).mpr huv, hQ1Q hvQ1⟩⟩
          exact ((Finset.mem_sdiff.mp (hS2_sub_Q2 hvS2)).2 hvQ1).elim
        · have huS2 : u ∈ S₂ := Finset.mem_biUnion.mpr
            ⟨v, hvR1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H v u).mpr huv.symm, hQ1Q huQ1⟩⟩
          exact ((Finset.mem_sdiff.mp (hS2_sub_Q2 huS2)).2 huQ1).elim
        · rw [hQ1eq] at huQ1 hvQ1
          have hne := H.ne_of_adj huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at huQ1 hvQ1 ⊢
          rcases huQ1 with rfl | rfl <;> rcases hvQ1 with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl rfl
          · exact Or.inl Sym2.eq_swap
          · exact (hne rfl).elim
      · have hmem_B : ∀ w : V, w ∉ A → w ∈ R₂ ∨ w ∈ Q₂ := by
          intro w hw
          rcases hcover w with hwQ | hwR1 | hwR2
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨hwQ, fun h ↦ hw (Finset.mem_union_right _ h)⟩)
          · exact (hw (Finset.mem_union_left _ hwR1)).elim
          · exact Or.inl hwR2
        rcases hmem_B u huNA with huR2 | huQ2 <;> rcases hmem_B v hvNA with hvR2 | hvQ2
        · exact (hR2_indep u huR2 v hvR2 huv).elim
        · have hvS1 : v ∈ S₁ := Finset.mem_biUnion.mpr
            ⟨u, huR2, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H u v).mpr huv, (Finset.mem_sdiff.mp hvQ2).1⟩⟩
          exact ((Finset.mem_sdiff.mp hvQ2).2 (Finset.mem_union_left _ hvS1)).elim
        · have huS1 : u ∈ S₁ := Finset.mem_biUnion.mpr
            ⟨v, hvR2, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H v u).mpr huv.symm, (Finset.mem_sdiff.mp huQ2).1⟩⟩
          exact ((Finset.mem_sdiff.mp huQ2).2 (Finset.mem_union_left _ huS1)).elim
        · rw [hQ2eq] at huQ2 hvQ2
          have hne := H.ne_of_adj huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at huQ2 hvQ2 ⊢
          rcases huQ2 with rfl | rfl <;> rcases hvQ2 with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inr rfl
          · exact Or.inr Sym2.eq_swap
          · exact (hne rfl).elim
  exact (Finset.card_le_card hmono_sub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- **Unconditional Integral DBTL for `ν_3(H) ≤ 1` (ALL Finite Orders `n : ℕ`):**
Every finite simple graph `H` on `n` vertices with `n.choose 2 < 2 * |E(H)|` and
`∀ T, IsTrianglePacking H T → T.card ≤ 1` satisfies `SatisfiesDBTL H`. -/
theorem dbtl_of_nu_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdense : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hnu : ∀ T : Finset (Finset V), IsTrianglePacking H T → T.card ≤ 1) :
    SatisfiesDBTL H := by
  classical
  by_cases hfree : H.CliqueFree 3
  · obtain ⟨A, hA⟩ := exists_bipartite_cut_of_cliqueFree_three_dense H hfree hdense
    exact ⟨A, ∅, ⟨by simp, by simp⟩, by rw [hA, Finset.card_empty]; norm_num⟩
  · -- H has at least one triangle t₀, giving a valid packing P = {t₀} of size 1!
    obtain ⟨u₀, v₀, w₀, hu₀v₀, hu₀w₀, hv₀w₀⟩ := exists_triangle_of_not_cliqueFree_three hfree
    let P : Finset (Finset V) := {{u₀, v₀, w₀}}
    have hP : IsTrianglePacking H P := ⟨fun t ht ↦ by
      rw [Finset.mem_singleton.mp ht]; exact isNClique_three_triple hu₀v₀ hu₀w₀ hv₀w₀, by simp [P]⟩
    have hPcard : P.card = 1 := Finset.card_singleton _
    suffices hcut : ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ 2 by
      obtain ⟨A, hA⟩ := hcut
      exact ⟨A, P, hP, by rw [hPcard]; exact hA⟩
    rcases exists_single_edge_or_k4_of_nu_le_one H hnu hfree with
      ⟨e, he, hbook⟩ | ⟨Q, hQ, hQall⟩
    · -- Case 1: Single-edge book (`S = {e}`)!
      by_cases hn8 : 8 ≤ Fintype.card V
      · obtain ⟨A, hA⟩ := exists_cut_mono_le_transversal_of_large_n H {e}
          (Finset.singleton_subset_iff.mpr he) (by simpa using hbook) hdense (by simp; omega)
        exact ⟨A, hA.trans (by simp)⟩
      · let F := H.deleteEdges (({e} : Finset (Sym2 V)) : Set (Sym2 V))
        have hFfree : F.CliqueFree 3 := by simpa [F] using hbook
        have hFcard : F.edgeFinset.card + 1 = H.edgeFinset.card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr he)
          dsimp only [F]
          rw [edgeFinset_deleteEdges_eq H {e}]
          simpa using this
        have hsmall : Fintype.card V ≤ 5 ∨
            (Fintype.card V = 6 ∧ 7 ≤ F.edgeFinset.card) ∨
            (Fintype.card V = 7 ∧ 10 ≤ F.edgeFinset.card) := by
          have : Fintype.card V ≤ 5 ∨ Fintype.card V = 6 ∨ Fintype.card V = 7 := by omega
          rcases this with h | h | h
          · exact Or.inl h
          · refine Or.inr (Or.inl ⟨h, ?_⟩)
            have hch : (Fintype.card V).choose 2 = 15 := by rw [h]; rfl
            omega
          · refine Or.inr (Or.inr ⟨h, ?_⟩)
            have hch : (Fintype.card V).choose 2 = 21 := by rw [h]; rfl
            omega
        obtain ⟨A, hA⟩ := exists_cut_mono_le_one_of_cliqueFree_three_small F hFfree hsmall
        have hstep := mono_le_mono_deleteEdges_add_card H {e} A
        have hstep' : (H.edgeFinset \ cutEdges H A).card ≤ (F.edgeFinset \ cutEdges F A).card + 1 := by
          simpa [F] using hstep
        exact ⟨A, by omega⟩
    · -- Case 2: Single K_4 `Q` containing ALL triangles of H!
      let R : Finset V := Finset.univ \ Q
      have hRQ_disj : Disjoint R Q := Finset.disjoint_sdiff.symm
      have hR_card_add : R.card + 4 = Fintype.card V := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
        rw [Finset.card_univ, hQ.2] at h; exact h
      -- Every vertex v ∈ R has ≤ 1 neighbor in Q (else triangle outside Q!)
      have hR_degQ : ∀ v ∈ R, (H.neighborFinset v ∩ Q).card ≤ 1 := by
        intro v hv
        by_contra hgt
        have hge2 : 2 ≤ (H.neighborFinset v ∩ Q).card := by omega
        obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq hge2
        obtain ⟨q₁, q₂, hq12, rfl⟩ := Finset.card_eq_two.mp hS2card
        have hq1 := Finset.mem_inter.mp (hS2sub (Finset.mem_insert_self q₁ {q₂}))
        have hq2 := Finset.mem_inter.mp (hS2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)))
        have hvQ : v ∈ Q := (hQall v q₁ q₂ ((SimpleGraph.mem_neighborFinset H v q₁).mp hq1.1)
          ((SimpleGraph.mem_neighborFinset H v q₂).mp hq2.1) (hQ.1 hq1.2 hq2.2 hq12)).1
        exact (Finset.mem_sdiff.mp hv).2 hvQ
      -- H[R] is triangle-free!
      have hR_tfree : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ¬ (H.Adj x y ∧ H.Adj x z ∧ H.Adj y z) := by
        intro x hx y _ z _ ⟨hxy, hxz, hyz⟩
        exact (Finset.mem_sdiff.mp hx).2 (hQall x y z hxy hxz hyz).1
      -- Partition H.edgeFinset into E_QQ (≤ 6), E_QR (≤ R.card), and E_RR (4 * |E_RR| ≤ R.card^2)!
      let EQQ := H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ Q)
      let EQR := H.edgeFinset.filter (fun e ↦ (∃ x ∈ e, x ∈ Q) ∧ (∃ y ∈ e, y ∈ R))
      let ERR := H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ R)
      have hpart : H.edgeFinset ⊆ EQQ ∪ EQR ∪ ERR := by
        intro e he
        cases e using Sym2.ind with
        | _ u v =>
          by_cases huQ : u ∈ Q <;> by_cases hvQ : v ∈ Q
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun x hx ↦ ?_⟩))
            rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
              ⟨u, Sym2.mem_mk_left u v, huQ⟩, ⟨v, Sym2.mem_mk_right u v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩⟩⟩))
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
              ⟨v, Sym2.mem_mk_right u v, hvQ⟩, ⟨u, Sym2.mem_mk_left u v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huQ⟩⟩⟩))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun x hx ↦ ?_⟩)
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
      have hEQQ_le : EQQ.card ≤ 6 := by
        have hsub : EQQ.image (fun e : Sym2 V ↦ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e)) ⊆ Q.powersetCard 2 := by
          intro s hs; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
          cases e using Sym2.ind with
          | _ u v =>
            obtain ⟨heH, hQmem⟩ := Finset.mem_filter.mp he
            have hp : (Finset.univ : Finset V).filter (fun x ↦ x ∈ s(u, v)) = {u, v} := by
              ext x; simp [Sym2.mem_iff]
            rw [hp]
            refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heH))⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx | hx
            · rw [hx]; exact hQmem u (Sym2.mem_mk_left u v)
            · rw [hx]; exact hQmem v (Sym2.mem_mk_right u v)
        have hinj : Set.InjOn (fun e : Sym2 V ↦ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e)) (EQQ : Set (Sym2 V)) := by
          intro e₁ he₁ e₂ he₂ heq
          cases e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            cases e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              dsimp only at heq
              have h1 : (Finset.univ : Finset V).filter (fun x ↦ x ∈ s(u₁, v₁)) = {u₁, v₁} := by
                ext x; simp [Sym2.mem_iff]
              have h2 : (Finset.univ : Finset V).filter (fun x ↦ x ∈ s(u₂, v₂)) = {u₂, v₂} := by
                ext x; simp [Sym2.mem_iff]
              rw [h1, h2] at heq
              have hne1 := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1)
              have hu1 : u₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ by simp
              have hv1 : v₁ ∈ ({u₂, v₂} : Finset V) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
              rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
              · exact (hne1 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hne1 rfl).elim
        calc
          EQQ.card = (EQQ.image (fun e : Sym2 V ↦ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e))).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Q.powersetCard 2).card := Finset.card_le_card hsub
          _ = 6 := by rw [Finset.card_powersetCard, hQ.2]; rfl
      have hEQR_le : EQR.card ≤ R.card := by
        have hsub : EQR ⊆ R.biUnion (fun v ↦ (H.neighborFinset v ∩ Q).image (fun q ↦ s(v, q))) := by
          intro e he
          cases e using Sym2.ind with
          | _ u v =>
            obtain ⟨heH, ⟨x, hx, hxQ⟩, ⟨y, hy, hyR⟩⟩ := Finset.mem_filter.mp he
            have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
            rw [Sym2.mem_iff] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · rw [hx] at hxQ; rw [hy] at hyR; exact ((Finset.mem_sdiff.mp hyR).2 hxQ).elim
            · rw [hx] at hxQ; rw [hy] at hyR
              exact Finset.mem_biUnion.mpr ⟨v, hyR, Finset.mem_image.mpr
                ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H v u).mpr huv.symm, hxQ⟩, Sym2.eq_swap⟩⟩
            · rw [hx] at hxQ; rw [hy] at hyR
              exact Finset.mem_biUnion.mpr ⟨u, hyR, Finset.mem_image.mpr
                ⟨v, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H u v).mpr huv, hxQ⟩, rfl⟩⟩
            · rw [hx] at hxQ; rw [hy] at hyR; exact ((Finset.mem_sdiff.mp hyR).2 hxQ).elim
        calc
          EQR.card ≤ (R.biUnion (fun v ↦ (H.neighborFinset v ∩ Q).image (fun q ↦ s(v, q)))).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ v ∈ R, ((H.neighborFinset v ∩ Q).image (fun q ↦ s(v, q))).card := Finset.card_biUnion_le
          _ ≤ ∑ v ∈ R, (H.neighborFinset v ∩ Q).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ ≤ ∑ _v ∈ R, 1 := Finset.sum_le_sum fun v hv ↦ hR_degQ v hv
          _ = R.card := by simp
      have hERR_mantel : 4 * ERR.card ≤ R.card ^ 2 := by
        by_cases hRe : R = ∅
        · have : ERR = ∅ := by
            ext e; simp only [ERR, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            cases e using Sym2.ind with
            | _ u _ => intro _ h; exact Finset.notMem_empty u (hRe ▸ h u (Sym2.mem_mk_left u _))
          simp [this]
        · obtain ⟨r₀, hr₀R, hr₀max⟩ := Finset.exists_max_image R (fun r ↦ (H.neighborFinset r ∩ R).card)
            (Finset.nonempty_iff_ne_empty.mpr hRe)
          let AR := H.neighborFinset r₀ ∩ R
          let BR := R \ AR
          have hAR_indep : ∀ u ∈ AR, ∀ v ∈ AR, ¬ H.Adj u v := fun u hu v hv huv ↦
            hR_tfree r₀ hr₀R u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
              ⟨(SimpleGraph.mem_neighborFinset H r₀ u).mp (Finset.mem_inter.mp hu).1,
               (SimpleGraph.mem_neighborFinset H r₀ v).mp (Finset.mem_inter.mp hv).1, huv⟩
          have hsub : ERR ⊆ BR.biUnion (fun b ↦ (H.neighborFinset b ∩ R).image (fun w ↦ s(b, w))) := by
            intro e he
            cases e using Sym2.ind with
            | _ u v =>
              obtain ⟨heH, hRmem⟩ := Finset.mem_filter.mp he
              have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp heH
              have huR : u ∈ R := hRmem u (Sym2.mem_mk_left u v)
              have hvR : v ∈ R := hRmem v (Sym2.mem_mk_right u v)
              by_cases huAR : u ∈ AR
              · have hvBR : v ∈ BR := Finset.mem_sdiff.mpr ⟨hvR, fun hvAR ↦ hAR_indep u huAR v hvAR huv⟩
                exact Finset.mem_biUnion.mpr ⟨v, hvBR, Finset.mem_image.mpr
                  ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H v u).mpr huv.symm, huR⟩, Sym2.eq_swap⟩⟩
              · have huBR : u ∈ BR := Finset.mem_sdiff.mpr ⟨huR, huAR⟩
                exact Finset.mem_biUnion.mpr ⟨u, huBR, Finset.mem_image.mpr
                  ⟨v, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H u v).mpr huv, hvR⟩, rfl⟩⟩
          have hcard_le : ERR.card ≤ BR.card * AR.card := by
            calc
              ERR.card ≤ (BR.biUnion (fun b ↦ (H.neighborFinset b ∩ R).image (fun w ↦ s(b, w)))).card :=
                Finset.card_le_card hsub
              _ ≤ ∑ b ∈ BR, ((H.neighborFinset b ∩ R).image (fun w ↦ s(b, w))).card := Finset.card_biUnion_le
              _ ≤ ∑ b ∈ BR, (H.neighborFinset b ∩ R).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
              _ ≤ ∑ _b ∈ BR, AR.card := Finset.sum_le_sum fun b hb ↦ hr₀max b (Finset.mem_sdiff.mp hb).1
              _ = BR.card * AR.card := by simp
          have hARBR : BR.card + AR.card = R.card :=
            Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
          have hZ : (4 * (BR.card * AR.card) : ℤ) ≤ (R.card : ℤ) ^ 2 := by
            zify [← hARBR]
            nlinarith [sq_nonneg ((BR.card : ℤ) - (AR.card : ℤ))]
          have hnat : 4 * (BR.card * AR.card) ≤ R.card ^ 2 := by exact_mod_cast hZ
          omega
      have htot_edges : H.edgeFinset.card ≤ EQQ.card + EQR.card + ERR.card :=
        (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      -- Therefore 4|E(H)| ≤ 24 + 4*R.card + R.card^2; combined with n*(n-1)+2 ≤ 4|E(H)| => R.card ≤ 3!
      have hR_le3 : R.card ≤ 3 := by
        set n := Fintype.card V
        have h2ch := two_mul_choose_two n
        have h4m : n * (n - 1) + 2 ≤ 4 * H.edgeFinset.card := by omega
        have hZ : (n : ℤ) * ((n - 1 : ℕ) : ℤ) + 2 ≤ 24 + 4 * (R.card : ℤ) + (R.card : ℤ) ^ 2 := by
          have : n * (n - 1) + 2 ≤ 24 + 4 * R.card + R.card ^ 2 := by omega
          exact_mod_cast this
        have hn_eq : (n : ℤ) = (R.card : ℤ) + 4 := by exact_mod_cast hR_card_add.symm
        have h1 : 1 ≤ n := by omega
        have hnm1 : ((n - 1 : ℕ) : ℤ) = (R.card : ℤ) + 3 := by zify [h1]; linarith
        rw [hn_eq, hnm1] at hZ
        have : (R.card : ℤ) ≤ 3 := by nlinarith
        exact_mod_cast this
      -- Now split R.card ≤ 2 vs R.card = 3!
      have hbiUnion_le : ∀ S : Finset V, S ⊆ R →
          (S.biUnion (fun v ↦ H.neighborFinset v ∩ Q)).card ≤ S.card := fun S hSR ↦
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v hv ↦ hR_degQ v (hSR hv)).trans (by simp))
      by_cases hR2 : R.card ≤ 2
      · by_cases hadjR : ∃ x ∈ R, ∃ y ∈ R, H.Adj x y
        · obtain ⟨x, hxR, y, hyR, hxy⟩ := hadjR
          have hxy_ne : x ≠ y := H.ne_of_adj hxy
          have hReq : R = {x, y} := by
            have hsub : ({x, y} : Finset V) ⊆ R := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hxy_ne]; omega)).symm
          refine exists_cut_le_two_of_k4_split H Q {x} {y} hQ.2
            (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hxR).2)
            (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hyR).2)
            (Finset.disjoint_singleton.mpr hxy_ne)
            (fun v ↦ by
              by_cases hvQ : v ∈ Q
              · exact Or.inl hvQ
              · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩
                rw [hReq] at hvR; simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
                rcases hvR with rfl | rfl
                · exact Or.inr (Or.inl (Finset.mem_singleton_self _))
                · exact Or.inr (Or.inr (Finset.mem_singleton_self _)))
            (fun u hu v hv huv ↦ by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv; exact H.loopless.irrefl _ huv)
            (fun u hu v hv huv ↦ by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv; exact H.loopless.irrefl _ huv)
            ((hbiUnion_le {y} (Finset.singleton_subset_iff.mpr hyR)).trans (by simp))
            ((hbiUnion_le {x} (Finset.singleton_subset_iff.mpr hxR)).trans (by simp))
            (by
              rw [Finset.disjoint_left]
              intro q hq1 hq2
              simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, Finset.mem_inter,
                SimpleGraph.mem_neighborFinset] at hq1 hq2
              exact (Finset.mem_sdiff.mp hxR).2 (hQall x y q hxy hq2.1 hq1.1).1)
        · push Not at hadjR
          refine exists_cut_le_two_of_k4_split H Q R ∅ hQ.2 hRQ_disj (Finset.disjoint_empty_left Q)
            (Finset.disjoint_empty_right R)
            (fun v ↦ by
              by_cases hvQ : v ∈ Q
              · exact Or.inl hvQ
              · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩)))
            hadjR (by simp) (by simp) ((hbiUnion_le R (Finset.Subset.refl R)).trans hR2) (by simp)
      · -- R.card = 3 => n = 7, |E(H)| ≥ 11, EQQ ≤ 6, EQR ≤ 3 => ERR ≥ 2 => R = {x, y, z} is a path!
        have hR3 : R.card = 3 := by omega
        have hn7 : Fintype.card V = 7 := by omega
        have hch7 : (Fintype.card V).choose 2 = 21 := by rw [hn7]; rfl
        have hERR_ge2 : 2 ≤ ERR.card := by omega
        obtain ⟨x, y, z, hxy, hxz, hyz, hReq⟩ := Finset.card_eq_three.mp hR3
        have hERR_sub : ERR ⊆ {s(x, y), s(x, z), s(y, z)} := by
          intro e he
          cases e using Sym2.ind with
          | _ u v =>
            obtain ⟨heH, hRmem⟩ := Finset.mem_filter.mp he
            have huR := hRmem u (Sym2.mem_mk_left u v)
            have hvR := hRmem v (Sym2.mem_mk_right u v)
            have hne := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heH)
            rw [hReq] at huR hvR
            simp only [Finset.mem_insert, Finset.mem_singleton] at huR hvR ⊢
            rcases huR with rfl | rfl | rfl <;> rcases hvR with rfl | rfl | rfl
            · exact (hne rfl).elim
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl Sym2.eq_swap
            · exact (hne rfl).elim
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inr Sym2.eq_swap)
            · exact (hne rfl).elim
        have hex_path : ∃ m p q : V,
            m ∈ R ∧ p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ m ≠ p ∧ m ≠ q ∧
            H.Adj m p ∧ H.Adj m q ∧ ¬ H.Adj p q := by
          have hadj_or : (H.Adj x y ∧ H.Adj x z) ∨ (H.Adj y x ∧ H.Adj y z) ∨ (H.Adj z x ∧ H.Adj z y) := by
            by_contra hnone
            push Not at hnone
            have hle1 : ERR.card ≤ 1 := by
              by_cases h1 : H.Adj x y
              · have h2 : ¬ H.Adj x z := hnone.1 h1
                have h3 : ¬ H.Adj y z := hnone.2.1 h1.symm
                have hsub1 : ERR ⊆ {s(x, y)} := by
                  intro e he; have hm := hERR_sub he
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                  rcases hm with rfl | rfl | rfl
                  · rfl
                  · exact (h2 (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)).elim
                  · exact (h3 (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)).elim
                exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
              · by_cases h2 : H.Adj x z
                · have h3 : ¬ H.Adj y z := fun h ↦ hnone.2.2 h2.symm h.symm
                  have hsub1 : ERR ⊆ {s(x, z)} := by
                    intro e he; have hm := hERR_sub he
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                    rcases hm with rfl | rfl | rfl
                    · exact (h1 (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)).elim
                    · rfl
                    · exact (h3 (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)).elim
                  exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
                · have hsub1 : ERR ⊆ {s(y, z)} := by
                    intro e he; have hm := hERR_sub he
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                    rcases hm with rfl | rfl | rfl
                    · exact (h1 (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)).elim
                    · exact (h2 (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)).elim
                    · rfl
                  exact (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _)
            omega
          rcases hadj_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨x, y, z, hReq ▸ by simp, hReq ▸ by simp, hReq ▸ by simp,
              hyz, hxy, hxz, h1, h2, fun h ↦ hR_tfree x (hReq ▸ by simp) y (hReq ▸ by simp) z (hReq ▸ by simp) ⟨h1, h2, h⟩⟩
          · exact ⟨y, x, z, hReq ▸ by simp, hReq ▸ by simp, hReq ▸ by simp,
              hxz, hxy.symm, hyz, h1, h2, fun h ↦ hR_tfree y (hReq ▸ by simp) x (hReq ▸ by simp) z (hReq ▸ by simp) ⟨h1, h2, h⟩⟩
          · exact ⟨z, x, y, hReq ▸ by simp, hReq ▸ by simp, hReq ▸ by simp,
              hxy, hxz.symm, hyz.symm, h1, h2, fun h ↦ hR_tfree z (hReq ▸ by simp) x (hReq ▸ by simp) y (hReq ▸ by simp) ⟨h1, h2, h⟩⟩
        obtain ⟨m, p, q, hmR, hpR, hqR, hpq, hmp, hmq, hadj_mp, hadj_mq, hnadj_pq⟩ := hex_path
        have hReq_mpq : R = {m, p, q} := by
          have hsub : ({m, p, q} : Finset V) ⊆ R := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hc3 : ({m, p, q} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hpq]
            · simp [hmp, hmq]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        refine exists_cut_le_two_of_k4_split H Q {m} {p, q} hQ.2
          (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hmR).2)
          (by rw [Finset.disjoint_left]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact (Finset.mem_sdiff.mp hpR).2
              · exact (Finset.mem_sdiff.mp hqR).2)
          (Finset.disjoint_singleton_left.mpr (by simp [hmp, hmq]))
          (fun v ↦ by
            by_cases hvQ : v ∈ Q
            · exact Or.inl hvQ
            · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩
              rw [hReq_mpq] at hvR; simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
              rcases hvR with rfl | rfl | rfl
              · exact Or.inr (Or.inl (Finset.mem_singleton_self _))
              · exact Or.inr (Or.inr (by simp))
              · exact Or.inr (Or.inr (by simp)))
          (fun u hu v hv huv ↦ by rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv; exact H.loopless.irrefl _ huv)
          (fun u hu v hv huv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact H.loopless.irrefl _ huv
            · exact hnadj_pq huv
            · exact hnadj_pq huv.symm
            · exact H.loopless.irrefl _ huv)
          ((hbiUnion_le {p, q} (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)).trans (by rw [Finset.card_pair hpq]))
          ((hbiUnion_le {m} (Finset.singleton_subset_iff.mpr hmR)).trans (by simp))
          (by
            rw [Finset.disjoint_left]
            intro r hr1 hr2
            obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hr1
            simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset] at hr2
            have hwr : H.Adj w r := (SimpleGraph.mem_neighborFinset H w r).mp (Finset.mem_inter.mp hrw).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw
            · rw [hw] at hwr; exact (Finset.mem_sdiff.mp hmR).2 (hQall m p r hadj_mp hr2.1 hwr).1
            · rw [hw] at hwr; exact (Finset.mem_sdiff.mp hmR).2 (hQall m q r hadj_mq hr2.1 hwr).1)

/-- **Explicit Cut-Size Form (`exists_cut_mono_le_two_of_nu_le_one`):**
Every finite simple graph `H` on `n` vertices with `n.choose 2 < 2 * |E(H)|` and `ν_3(H) ≤ 1`
has a bipartition `A` with at most `2` monochromatic edges. -/
theorem exists_cut_mono_le_two_of_nu_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdense : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hnu : ∀ T : Finset (Finset V), IsTrianglePacking H T → T.card ≤ 1) :
    ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ 2 := by
  obtain ⟨A, P, hP, hle⟩ := dbtl_of_nu_le_one H hdense hnu
  exact ⟨A, hle.trans (Nat.mul_le_mul_left 2 (hnu P hP))⟩

/-! ### Part 5: Neighborhood-Matching Triangle Packing (`|M_v| ≤ ν_3(H)`) -/

/-- **Neighborhood-Matching Triangle Packing Lemma:**
For any vertex `v : V` and any set `M` of pairwise vertex-disjoint edges inside `N_H(v)`,
lifting each `e ∈ M` to `{v} ∪ endpoints(e)` yields a valid edge-disjoint triangle packing `P`
in `H` with `P.card = M.card` (certifying `|M_v| ≤ ν_3(H)`). -/
theorem exists_trianglePacking_of_neighbor_matching {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) (M : Finset (Sym2 V))
    (hM_edge : ∀ e ∈ M, e ∈ H.edgeFinset)
    (hM_nbr : ∀ e ∈ M, ∀ x ∈ e, H.Adj v x)
    (hM_disj : (M : Set (Sym2 V)).Pairwise (fun e₁ e₂ ↦ ∀ x : V, x ∈ e₁ → x ∉ e₂)) :
    ∃ P : Finset (Finset V), IsTrianglePacking H P ∧ P.card = M.card := by
  classical
  let lift : Sym2 V → Finset V := fun e ↦ insert v ((Finset.univ : Finset V).filter (fun x ↦ x ∈ e))
  have hlift_mk : ∀ u w : V, lift s(u, w) = {v, u, w} := by
    intro u w
    ext x
    simp [lift, Sym2.mem_iff]
  have hlift_clique : ∀ e ∈ M, H.IsNClique 3 (lift e) := by
    intro e he
    cases e using Sym2.ind with
    | _ u w =>
      rw [hlift_mk]
      exact isNClique_three_triple
        (hM_nbr s(u, w) he u (Sym2.mem_mk_left u w))
        (hM_nbr s(u, w) he w (Sym2.mem_mk_right u w))
        (SimpleGraph.mem_edgeFinset.mp (hM_edge s(u, w) he))
  have hlift_inter : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → (lift e₁ ∩ lift e₂).card ≤ 1 := by
    intro e₁ he₁ e₂ he₂ hne
    have hsub : lift e₁ ∩ lift e₂ ⊆ {v} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      simp only [lift, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h1 | h1
      · rw [h1]; exact Finset.mem_singleton_self v
      · rcases h2 with h2 | h2
        · rw [h2]; exact Finset.mem_singleton_self v
        · exact (hM_disj he₁ he₂ hne x h1 h2).elim
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
  have hlift_inj : Set.InjOn lift (M : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    have hle1 := hlift_inter e₁ he₁ e₂ he₂ hne
    rw [heq, Finset.inter_self, (hlift_clique e₂ he₂).2] at hle1
    omega
  refine ⟨M.image lift, ⟨?_, ?_⟩, Finset.card_image_of_injOn hlift_inj⟩
  · intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    exact hlift_clique e he
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
    exact hlift_inter e₁ he₁ e₂ he₂ (fun h ↦ hne (h ▸ rfl))

end Erdos167.IntegralPrep
