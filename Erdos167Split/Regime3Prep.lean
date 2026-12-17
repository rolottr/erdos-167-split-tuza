import Mathlib

/-!
# Supporting lemmas: neighbourhood cuts, common degrees and fractional bounds

Imported by `Erdos167Split/CardSeven.lean`. Its main contents:

* Bounds on the monochromatic edges of the cut defined by the neighbourhood of a vertex of
  maximum degree, in terms of the triangles at that vertex.
* An identity summing, over all vertices `v`, the monochromatic edges of the neighbourhood cut of
  `v`.
* Inequalities between common degrees of edges and fractional triangle covers, and fractional
  forms of DBTL for dense graphs under conditions on common degrees.
* A family of edge bounds involving fractional triangle covers with a parameter `λ ∈ [0, 3/2]`.

The definitions `IsTrianglePacking`, `CanBeMadeTriangleFree`, `IsSplitGraph`, `cutEdges`,
`SatisfiesDBTL` and `IsFractionalTriangleCover` of this namespace have the same bodies as the
corresponding definitions in `Erdos167Split/Definitions.lean` and `Erdos167Split/FurediPrep.lean`.

These declarations are kernel-checked as part of the build, but only the declarations listed in
`Audit.lean` are claims of this repository.

Provenance: `experiments/shared_specs/Erdos167Regime3Prep.lean` of the development repository.
Only this header comment was rewritten. Everything after it is unchanged.
-/

namespace Erdos167.Regime3Prep

/-! ### Spec-Parity Definitions (`rfl` match to `Erdos167Def.lean` & `Erdos167FurediPrep.lean`) -/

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

/-- Common degree (codegree) of an edge `e`: number of vertices adjacent to every endpoint of `e`. -/
def commonDeg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (e : Sym2 V) : ℕ :=
  (Finset.univ.filter (fun v ↦ ∀ x ∈ e, H.Adj v x)).card

/-- Number of edges inside `N_H(v₀)` (equivalently, number of triangles incident to `v₀`). -/
def incidentTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V) : ℕ :=
  (H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, H.Adj v₀ x)).card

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

private theorem card_add_sdiff_eq {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    s.card + (t \ s).card = t.card := by
  rw [add_comm, Finset.card_sdiff_add_card_eq_card h]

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

private theorem commonDeg_mk {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    commonDeg H s(u, v) = (H.neighborFinset u ∩ H.neighborFinset v).card := by
  unfold commonDeg
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset, Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨(h u (Or.inl rfl)).symm, (h v (Or.inr rfl)).symm⟩
  · rintro ⟨hu, hv⟩ x (rfl | rfl)
    · exact hu.symm
    · exact hv.symm

private theorem commonDeg_le_card_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {e : Sym2 V} (he : e ∈ H.edgeFinset) :
    commonDeg H e ≤ Fintype.card V - 2 := by
  cases e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hne : u ≠ v := H.ne_of_adj huv
    rw [commonDeg_mk]
    have hsub : H.neighborFinset u ∩ H.neighborFinset v ⊆ ((Finset.univ : Finset V).erase u).erase v := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwu, hwv⟩
      have h1 : H.Adj u w := (SimpleGraph.mem_neighborFinset H u w).mp hwu
      have h2 : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hwv
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj h2).symm,
        Finset.mem_erase.mpr ⟨(H.ne_of_adj h1).symm, Finset.mem_univ w⟩⟩
    have hcard_er : (((Finset.univ : Finset V).erase u).erase v).card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    exact (Finset.card_le_card hsub).trans_eq hcard_er

private theorem sum_ordered_adj_eq_two_mul_edge_sum {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (g : Sym2 V → ℝ) :
    ∑ u : V, ∑ v : V, (if H.Adj u v then g s(u, v) else 0) =
      2 * ∑ e ∈ H.edgeFinset, g e := by
  let P : Finset (V × V) := (Finset.univ : Finset (V × V)).filter (fun p ↦ H.Adj p.1 p.2)
  have hPsum : ∑ u : V, ∑ v : V, (if H.Adj u v then g s(u, v) else 0) =
      ∑ p ∈ P, g s(p.1, p.2) := by
    rw [Finset.sum_filter, ← Finset.sum_product']
    rfl
  rw [hPsum]
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ H.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2)) hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  cases e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hne : (u, v) ≠ (v, u) := by
      intro h
      exact H.ne_of_adj huv (congrArg Prod.fst h)
    have hfib : P.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair hne, Sym2.eq_swap]
    ring

/-! ### Part 1: Max-Degree Triangle-Star Stability -/

/-- **Max-Degree Triangle-Star Stability (exact ×4 form):**
For every finite simple graph `H` on `n` vertices and every maximum-degree vertex `v₀`,
`4 * (|E(H)| + |mono(N(v₀))|) ≤ n² + 8 * incidentTriangles H v₀`.
When `H` is triangle-free, `incidentTriangles H v₀ = 0`, recovering Füredi's 2015 stability theorem. -/
theorem furedi_max_degree_triangle_star_mul4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V)
    (hmax : ∀ u : V, H.degree u ≤ H.degree v₀) :
    4 * (H.edgeFinset.card + (H.edgeFinset \ cutEdges H (H.neighborFinset v₀)).card) ≤
      (Fintype.card V) ^ 2 + 8 * incidentTriangles H v₀ := by
  classical
  let A : Finset V := H.neighborFinset v₀
  let B : Finset V := Finset.univ \ A
  let EAA : Finset (Sym2 V) := H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ A)
  let EBB : Finset (Sym2 V) := H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∉ A)
  have hEAA_eq : EAA = H.edgeFinset.filter (fun e ↦ ∀ x ∈ e, H.Adj v₀ x) := by
    ext e
    simp only [EAA, A, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  have hEAA_card : EAA.card = incidentTriangles H v₀ := by
    rw [hEAA_eq]; rfl
  have hmono_eq : H.edgeFinset \ cutEdges H A = EAA ∪ EBB := by
    ext e
    cases e using Sym2.ind with
    | _ u v =>
      rw [mem_monoEdges_mk_iff, Finset.mem_union]
      simp only [EAA, EBB, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff]
      constructor
      · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact Or.inl ⟨hadj, fun x hx ↦ hx.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
        · exact Or.inr ⟨hadj, fun x hx ↦ hx.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
      · rintro (⟨hadj, hA⟩ | ⟨hadj, hB⟩)
        · exact ⟨hadj, Or.inl ⟨hA u (Or.inl rfl), hA v (Or.inr rfl)⟩⟩
        · exact ⟨hadj, Or.inr ⟨hB u (Or.inl rfl), hB v (Or.inr rfl)⟩⟩
  have hdisj_AABB : Disjoint EAA EBB := by
    rw [Finset.disjoint_left]
    intro e heA heB
    cases e using Sym2.ind with
    | _ u v =>
      have huA : u ∈ A := (Finset.mem_filter.mp heA).2 u (Sym2.mem_mk_left u v)
      have huB : u ∉ A := (Finset.mem_filter.mp heB).2 u (Sym2.mem_mk_left u v)
      exact huB huA
  have hmono_card : (H.edgeFinset \ cutEdges H A).card = EAA.card + EBB.card := by
    rw [hmono_eq, Finset.card_union_of_disjoint hdisj_AABB]
  have hcut_add : (cutEdges H A).card + (H.edgeFinset \ cutEdges H A).card = H.edgeFinset.card :=
    card_add_sdiff_eq (cutEdges_subset_edgeFinset H A)
  -- Double count ∑ b ∈ B, H.degree b = |cutEdges H A| + 2 * |EBB|
  have hsum_deg_B : ∑ b ∈ B, H.degree b = (cutEdges H A).card + 2 * EBB.card := by
    have hstep1 : ∑ b ∈ B, H.degree b =
        ∑ b ∈ B, ∑ e ∈ H.edgeFinset, (if b ∈ e then 1 else 0) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← card_incident_edges_eq_degree H b, Finset.card_filter]
    rw [hstep1, Finset.sum_comm]
    have hper_e : ∀ e ∈ H.edgeFinset,
        ∑ b ∈ B, (if b ∈ e then (1 : ℕ) else 0) =
          (if e ∈ cutEdges H A then 1 else 0) + (if e ∈ EBB then 2 else 0) := by
      intro e he
      cases e using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have huv : u ≠ v := H.ne_of_adj hadj
        have hfilt : B.filter (fun b ↦ b ∈ s(u, v)) =
            (if u ∈ B then {u} else ∅) ∪ (if v ∈ B then {v} else ∅) := by
          ext b
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union]
          constructor
          · rintro ⟨hbB, rfl | rfl⟩
            · exact Or.inl (by simp [hbB])
            · exact Or.inr (by simp [hbB])
          · intro h
            rcases h with hu | hv
            · split_ifs at hu with h1
              · rw [Finset.mem_singleton.mp hu]; exact ⟨h1, Or.inl rfl⟩
              · exact (Finset.notMem_empty _ hu).elim
            · split_ifs at hv with h2
              · rw [Finset.mem_singleton.mp hv]; exact ⟨h2, Or.inr rfl⟩
              · exact (Finset.notMem_empty _ hv).elim
        rw [← Finset.card_filter, hfilt]
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · have huB : u ∉ B := by simp [B, huA]
          have hvB : v ∉ B := by simp [B, hvA]
          have hnc : s(u, v) ∉ cutEdges H A := by rw [mem_cutEdges_mk_iff]; simp [huA, hvA]
          have hnbb : s(u, v) ∉ EBB := by
            intro h; exact (Finset.mem_filter.mp h).2 u (Sym2.mem_mk_left u v) huA
          simp [huB, hvB, hnc, hnbb]
        · have huB : u ∉ B := by simp [B, huA]
          have hvB : v ∈ B := by simp [B, hvA]
          have hc : s(u, v) ∈ cutEdges H A := (mem_cutEdges_mk_iff H A).mpr ⟨hadj, Or.inl ⟨huA, hvA⟩⟩
          have hnbb : s(u, v) ∉ EBB := by
            intro h; exact (Finset.mem_filter.mp h).2 u (Sym2.mem_mk_left u v) huA
          simp [huB, hvB, hc, hnbb]
        · have huB : u ∈ B := by simp [B, huA]
          have hvB : v ∉ B := by simp [B, hvA]
          have hc : s(u, v) ∈ cutEdges H A := (mem_cutEdges_mk_iff H A).mpr ⟨hadj, Or.inr ⟨huA, hvA⟩⟩
          have hnbb : s(u, v) ∉ EBB := by
            intro h; exact (Finset.mem_filter.mp h).2 v (Sym2.mem_mk_right u v) hvA
          simp [huB, hvB, hc, hnbb]
        · have huB : u ∈ B := by simp [B, huA]
          have hvB : v ∈ B := by simp [B, hvA]
          have hnc : s(u, v) ∉ cutEdges H A := by rw [mem_cutEdges_mk_iff]; simp [huA, hvA]
          have hbb : s(u, v) ∈ EBB := by
            refine Finset.mem_filter.mpr ⟨he, fun x hx ↦ ?_⟩
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> assumption
          simp only [huB, hvB, ↓reduceIte, hnc, hbb, zero_add]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr huv),
            Finset.card_singleton, Finset.card_singleton]
    rw [Finset.sum_congr rfl hper_e, Finset.sum_add_distrib]
    have h1 : ∑ e ∈ H.edgeFinset, (if e ∈ cutEdges H A then (1 : ℕ) else 0) = (cutEdges H A).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (cutEdges_subset_edgeFinset H A)]
    have h2 : ∑ e ∈ H.edgeFinset, (if e ∈ EBB then (2 : ℕ) else 0) = 2 * EBB.card := by
      have hsub : EBB ⊆ H.edgeFinset := Finset.filter_subset _ _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2]
  have hsum_le : ∑ b ∈ B, H.degree b ≤ B.card * A.card := by
    calc
      ∑ b ∈ B, H.degree b ≤ ∑ _b ∈ B, A.card := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hmax b
      _ = B.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  have hAB_card : A.card + B.card = Fintype.card V := by
    have h := card_add_sdiff_eq (Finset.subset_univ A)
    simpa [B, Finset.card_univ] using h
  have h4AB : 4 * (B.card * A.card) ≤ (Fintype.card V) ^ 2 := by
    zify [← hAB_card]
    nlinarith [sq_nonneg ((A.card : ℤ) - (B.card : ℤ))]
  have hcomb : H.edgeFinset.card + (H.edgeFinset \ cutEdges H A).card =
      ∑ b ∈ B, H.degree b + 2 * incidentTriangles H v₀ := by
    omega
  change 4 * (H.edgeFinset.card + (H.edgeFinset \ cutEdges H A).card) ≤
    (Fintype.card V) ^ 2 + 8 * incidentTriangles H v₀
  omega

/-- **Max-Degree Triangle-Star Stability (floor-division form):**
`|E(H)| + |mono(N(v₀))| ≤ n² / 4 + 2 * incidentTriangles H v₀`. -/
theorem furedi_max_degree_triangle_star {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V)
    (hmax : ∀ u : V, H.degree u ≤ H.degree v₀) :
    H.edgeFinset.card + (H.edgeFinset \ cutEdges H (H.neighborFinset v₀)).card ≤
      (Fintype.card V) ^ 2 / 4 + 2 * incidentTriangles H v₀ := by
  have h := furedi_max_degree_triangle_star_mul4 H v₀ hmax
  omega

/-- **Turán-Dense Max-Degree Triangle-Star Corollary:**
If `n² ≤ 4 * |E(H)|` and `v₀` has maximum degree, then `|mono(N(v₀))| ≤ 2 * incidentTriangles H v₀`. -/
theorem mono_neighbor_le_two_mul_incidentTriangles_of_turan_dense {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hturan : (Fintype.card V) ^ 2 ≤ 4 * H.edgeFinset.card)
    (v₀ : V) (hmax : ∀ u : V, H.degree u ≤ H.degree v₀) :
    (H.edgeFinset \ cutEdges H (H.neighborFinset v₀)).card ≤ 2 * incidentTriangles H v₀ := by
  have h := furedi_max_degree_triangle_star_mul4 H v₀ hmax
  omega

/-! ### Part 2: Exact Global Neighborhood-Cut Identity -/

/-- **Exact Global Neighborhood-Cut Identity:**
Averaging the neighborhood bipartitions `(N_H(v), N_H(v)ᶜ)` over all `v ∈ V` satisfies the exact
combinatorial identity
`∑ v : V, |mono(N(v))| + ∑ x : V, (H.degree x)² = n * |E(H)| + 2 * ∑ e ∈ H.edgeFinset, commonDeg H e`. -/
theorem sum_mono_neighbor_cut_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ v : V, (H.edgeFinset \ cutEdges H (H.neighborFinset v)).card +
        ∑ x : V, (H.degree x) ^ 2 =
      Fintype.card V * H.edgeFinset.card + 2 * ∑ e ∈ H.edgeFinset, commonDeg H e := by
  classical
  -- Step 1: Swap summation on ∑ v, |mono(N(v))|
  have hswap_mono : ∑ v : V, (H.edgeFinset \ cutEdges H (H.neighborFinset v)).card =
      ∑ e ∈ H.edgeFinset,
        (Finset.univ.filter (fun v : V ↦ e ∈ H.edgeFinset \ cutEdges H (H.neighborFinset v))).card := by
    have h1 : ∀ v : V, (H.edgeFinset \ cutEdges H (H.neighborFinset v)).card =
        ∑ e ∈ H.edgeFinset, (if e ∈ H.edgeFinset \ cutEdges H (H.neighborFinset v) then 1 else 0) := by
      intro v
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr Finset.sdiff_subset]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.card_filter]
  -- Step 2: Double count ∑ x, (deg x)^2 = ∑ e ∈ E, (∑ x ∈ univ.filter (· ∈ e), deg x)
  have hswap_deg : ∑ x : V, (H.degree x) ^ 2 =
      ∑ e ∈ H.edgeFinset, ∑ x ∈ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e), H.degree x := by
    have h1 : ∑ x : V, (H.degree x) ^ 2 =
        ∑ x : V, ∑ e ∈ H.edgeFinset, (if x ∈ e then H.degree x else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_incident_edges_eq_degree H x, sq]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_filter]
  -- Step 3: Per-edge inclusion-exclusion identity in ℕ
  have hper_e : ∀ e ∈ H.edgeFinset,
      (Finset.univ.filter (fun v : V ↦ e ∈ H.edgeFinset \ cutEdges H (H.neighborFinset v))).card +
          ∑ x ∈ (Finset.univ : Finset V).filter (fun x ↦ x ∈ e), H.degree x =
        Fintype.card V + 2 * commonDeg H e := by
    intro e he
    cases e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      have hne : x ≠ y := H.ne_of_adj hadj
      -- Degree sum over endpoints of s(x, y)
      have hpair : (Finset.univ : Finset V).filter (fun u ↦ u ∈ s(x, y)) = {x, y} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
          Finset.mem_insert, Finset.mem_singleton]
      have hdeg_xy : ∑ u ∈ (Finset.univ : Finset V).filter (fun u ↦ u ∈ s(x, y)), H.degree u =
          H.degree x + H.degree y := by
        rw [hpair, Finset.sum_pair hne]
      -- Split vertices v where s(x, y) is monochromatic in N(v) into (Nx ∩ Ny) ∪ (univ \ (Nx ∪ Ny))
      let Nx : Finset V := H.neighborFinset x
      let Ny : Finset V := H.neighborFinset y
      have hmono_set :
          (Finset.univ : Finset V).filter
              (fun v : V ↦ s(x, y) ∈ H.edgeFinset \ cutEdges H (H.neighborFinset v)) =
            (Nx ∩ Ny) ∪ (Finset.univ \ (Nx ∪ Ny)) := by
        ext v
        rw [Finset.mem_filter, mem_monoEdges_mk_iff, Finset.mem_union, Finset.mem_inter,
          Finset.mem_sdiff, Finset.mem_union]
        simp only [Nx, Ny, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨_, ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩⟩
          · exact Or.inl ⟨hvx.symm, hvy.symm⟩
          · refine Or.inr (fun h ↦ h.elim (fun h1 ↦ hvx h1.symm) (fun h2 ↦ hvy h2.symm))
        · rintro (⟨hxv, hyv⟩ | hnot)
          · exact ⟨hadj, Or.inl ⟨hxv.symm, hyv.symm⟩⟩
          · exact ⟨hadj, Or.inr ⟨fun h ↦ hnot (Or.inl h.symm), fun h ↦ hnot (Or.inr h.symm)⟩⟩
      have hdisj : Disjoint (Nx ∩ Ny) (Finset.univ \ (Nx ∪ Ny)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hv1).1)
      have hcard_mono :
          (Finset.univ.filter
              (fun v : V ↦ s(x, y) ∈ H.edgeFinset \ cutEdges H (H.neighborFinset v))).card =
            (Nx ∩ Ny).card + (Finset.univ \ (Nx ∪ Ny)).card := by
        rw [hmono_set, Finset.card_union_of_disjoint hdisj]
      have hIE : (Nx ∪ Ny).card + (Nx ∩ Ny).card = Nx.card + Ny.card :=
        Finset.card_union_add_card_inter Nx Ny
      have hcomp : (Nx ∪ Ny).card + (Finset.univ \ (Nx ∪ Ny)).card = Fintype.card V := by
        simpa [Finset.card_univ] using card_add_sdiff_eq (Finset.subset_univ (Nx ∪ Ny))
      have hNx : Nx.card = H.degree x := SimpleGraph.card_neighborFinset_eq_degree H x
      have hNy : Ny.card = H.degree y := SimpleGraph.card_neighborFinset_eq_degree H y
      have hcd : commonDeg H s(x, y) = (Nx ∩ Ny).card := commonDeg_mk H x y
      omega
  rw [hswap_mono, hswap_deg, ← Finset.sum_add_distrib, Finset.sum_congr rfl hper_e,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm H.edgeFinset.card,
    ← Finset.mul_sum]

/-! ### Part 3: Weighted Triangle-Cover Common-Degree Inequalities -/

private theorem sum_ordTris_first_edge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (V × V × V)).filter
        (fun t ↦ H.Adj t.1 t.2.1 ∧ H.Adj t.1 t.2.2 ∧ H.Adj t.2.1 t.2.2), f s(t.1, t.2.1) =
      2 * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * f e := by
  rw [Finset.sum_filter]
  have hprod :
      ∑ t : V × V × V,
          (if H.Adj t.1 t.2.1 ∧ H.Adj t.1 t.2.2 ∧ H.Adj t.2.1 t.2.2 then f s(t.1, t.2.1) else 0) =
        ∑ u : V, ∑ v : V, ∑ w : V,
          (if H.Adj u v ∧ H.Adj u w ∧ H.Adj v w then f s(u, v) else 0) := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun t _ ↦ ((t.1, t.2.1), t.2.2)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by
        rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
      (fun p _ ↦ ⟨(p.1.1, p.1.2, p.2), Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hprod]
  have hinner : ∀ u v : V,
      ∑ w : V, (if H.Adj u v ∧ H.Adj u w ∧ H.Adj v w then f s(u, v) else 0) =
        if H.Adj u v then (commonDeg H s(u, v) : ℝ) * f s(u, v) else 0 := by
    intro u v
    by_cases huv : H.Adj u v
    · simp only [huv, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [commonDeg_mk]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
    · simp [huv]
  simp_rw [hinner]
  exact sum_ordered_adj_eq_two_mul_edge_sum H (fun e ↦ (commonDeg H e : ℝ) * f e)

/-- **Weighted Triangle-Cover Common-Degree Inequality:**
For every fractional triangle cover `c` of `H`,
`∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) ≤ 3 * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e`. -/
theorem sum_commonDeg_le_three_mul_weighted_cover {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c) :
    ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) ≤
      3 * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e := by
  let ordTris : Finset (V × V × V) :=
    (Finset.univ : Finset (V × V × V)).filter
      (fun t ↦ H.Adj t.1 t.2.1 ∧ H.Adj t.1 t.2.2 ∧ H.Adj t.2.1 t.2.2)
  have h1 : ∑ t ∈ ordTris, (1 : ℝ) = 2 * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) := by
    have h := sum_ordTris_first_edge H (fun _ ↦ (1 : ℝ))
    simpa [ordTris] using h
  have h2 : ∑ t ∈ ordTris, c s(t.1, t.2.1) =
      2 * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e :=
    sum_ordTris_first_edge H c
  have hrot1 : ∑ t ∈ ordTris, c s(t.2.1, t.2.2) = ∑ t ∈ ordTris, c s(t.1, t.2.1) := by
    refine Finset.sum_bij (fun t _ ↦ (t.2.1, t.2.2, t.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23, h12.symm, h13.symm⟩
    · intro a _ b _ h
      rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · intro b hb
      rcases b with ⟨b1, b2, b3⟩
      rcases Finset.mem_filter.mp hb with ⟨_, h12, h13, h23⟩
      exact ⟨(b3, b1, b2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13.symm, h23.symm, h12⟩, rfl⟩
  have hrot2 : ∑ t ∈ ordTris, c s(t.1, t.2.2) = ∑ t ∈ ordTris, c s(t.1, t.2.1) := by
    refine Finset.sum_bij (fun t _ ↦ (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13, h12, h23.symm⟩
    · intro a _ b _ h
      rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · intro b hb
      rcases b with ⟨b1, b2, b3⟩
      rcases Finset.mem_filter.mp hb with ⟨_, h12, h13, h23⟩
      exact ⟨(b1, b3, b2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13, h12, h23.symm⟩, rfl⟩
  have htri_sum : ∑ t ∈ ordTris, (1 : ℝ) ≤
      ∑ t ∈ ordTris, (c s(t.1, t.2.1) + c s(t.1, t.2.2) + c s(t.2.1, t.2.2)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
    exact hc.2 t.1 t.2.1 t.2.2 h12 h13 h23
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrot1, hrot2, h1, h2] at htri_sum
  linarith

/-- **Uniform Max-Codegree Triangle-Cover Bound:**
If every edge of `H` lies in at most `D` triangles (`∀ e ∈ H.edgeFinset, commonDeg H e ≤ D`),
then `∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) ≤ 3 * (D : ℝ) * ∑ e ∈ H.edgeFinset, c e`. -/
theorem sum_commonDeg_le_three_mul_codeg_mul_cover {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (hD : ∀ e ∈ H.edgeFinset, commonDeg H e ≤ D)
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c) :
    ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) ≤
      3 * (D : ℝ) * ∑ e ∈ H.edgeFinset, c e := by
  have h1 := sum_commonDeg_le_three_mul_weighted_cover H c hc
  have h2 : ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e ≤
      (D : ℝ) * ∑ e ∈ H.edgeFinset, c e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD e he) (hc.1 e)
  linarith

/-! ### Part 4: Regime-3 Neighborhood-Cut & Hybrid Codegree Fractional DBTL -/

/-- **Local-MaxCut Bound (`2 τ_bip(H) ≤ |E(H)|`):**
Self-contained local-swap proof that every finite simple graph `H` has a bipartition `A`
with `2 * |mono(A)| ≤ |E(H)|`. -/
theorem exists_cut_two_mul_mono_le_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ A : Finset V, 2 * (H.edgeFinset \ cutEdges H A).card ≤ H.edgeFinset.card := by
  classical
  obtain ⟨A, _, hAmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun A ↦ (cutEdges H A).card) ⟨∅, Finset.mem_univ _⟩
  refine ⟨A, ?_⟩
  have hcut_add : (cutEdges H A).card + (H.edgeFinset \ cutEdges H A).card = H.edgeFinset.card :=
    card_add_sdiff_eq (cutEdges_subset_edgeFinset H A)
  have hflip : ∀ v : V,
      (H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ H.edgeFinset \ cutEdges H A)).card ≤
      (H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ cutEdges H A)).card := by
    intro v
    let B : Finset V := if v ∈ A then A.erase v else insert v A
    have hB : (cutEdges H B).card ≤ (cutEdges H A).card := hAmax B (Finset.mem_univ B)
    let Sm := H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ H.edgeFinset \ cutEdges H A)
    let Sc := H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ cutEdges H A)
    let Ro := (cutEdges H A).filter (fun e ↦ v ∉ e)
    have hB_mem : ∀ x : V, x ≠ v → (x ∈ B ↔ x ∈ A) := by
      intro x hxv
      dsimp only [B]
      split_ifs with hv
      · exact Finset.mem_erase.trans (and_iff_right hxv)
      · exact Finset.mem_insert.trans (or_iff_right hxv)
    have hv_flip : v ∈ B ↔ v ∉ A := by
      dsimp only [B]
      split_ifs with hv
      · simp [hv]
      · simp [hv]
    have hcutA_eq : cutEdges H A = Ro ∪ Sc := by
      ext e
      simp only [Ro, Sc, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he
        by_cases hve : v ∈ e
        · exact Or.inr ⟨cutEdges_subset_edgeFinset H A he, hve, he⟩
        · exact Or.inl ⟨he, hve⟩
      · rintro (⟨he, _⟩ | ⟨_, _, he⟩) <;> exact he
    have hdisjA : Disjoint Ro Sc := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    have hcutB_eq : cutEdges H B = Ro ∪ Sm := by
      ext e
      cases e using Sym2.ind with
      | _ u w =>
        simp only [Ro, Sm, Finset.mem_union, Finset.mem_filter, mem_cutEdges_mk_iff,
          mem_monoEdges_mk_iff, SimpleGraph.mem_edgeFinset]
        by_cases hv : v ∈ s(u, w)
        · rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · constructor
            · rintro ⟨hadj, hside⟩
              refine Or.inr ⟨hadj, Sym2.mem_mk_left v w, hadj, ?_⟩
              have hne : w ≠ v := (H.ne_of_adj hadj).symm
              rw [hv_flip, hB_mem w hne] at hside
              exact hside.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨not_not.mp h1, h2⟩)
            · rintro (⟨_, hnv⟩ | ⟨hadj, _, _, hside⟩)
              · exact (hnv (Sym2.mem_mk_left v w)).elim
              · refine ⟨hadj, ?_⟩
                have hne : w ≠ v := (H.ne_of_adj hadj).symm
                rw [hv_flip, hB_mem w hne]
                exact hside.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨not_not.mpr h1, h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩)
          · constructor
            · rintro ⟨hadj, hside⟩
              refine Or.inr ⟨hadj, Sym2.mem_mk_right u v, hadj, ?_⟩
              have hne : u ≠ v := H.ne_of_adj hadj
              rw [hv_flip, hB_mem u hne] at hside
              exact hside.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, not_not.mp h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩)
            · rintro (⟨_, hnv⟩ | ⟨hadj, _, _, hside⟩)
              · exact (hnv (Sym2.mem_mk_right u v)).elim
              · refine ⟨hadj, ?_⟩
                have hne : u ≠ v := H.ne_of_adj hadj
                rw [hv_flip, hB_mem u hne]
                exact hside.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, not_not.mpr h2⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2⟩)
        · have huv : u ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_left u w)
          have hwv : w ≠ v := fun h ↦ hv (h ▸ Sym2.mem_mk_right u w)
          rw [hB_mem u huv, hB_mem w hwv]
          constructor
          · intro h; exact Or.inl ⟨h, hv⟩
          · rintro (⟨h, _⟩ | ⟨_, hve, _⟩)
            · exact h
            · exact (hv hve).elim
    have hdisjB : Disjoint Ro Sm := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    rw [hcutA_eq, Finset.card_union_of_disjoint hdisjA] at hB
    rw [hcutB_eq, Finset.card_union_of_disjoint hdisjB] at hB
    change Sm.card ≤ Sc.card
    omega
  have hsum_inc : ∀ S : Finset (Sym2 V), S ⊆ H.edgeFinset →
      ∑ v : V, (H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ S)).card = 2 * S.card := by
    intro S hS
    have h1 : ∀ v : V, (H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ S)).card =
        ∑ e ∈ S, (if v ∈ e then 1 else 0) := by
      intro v
      have hfeq : H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ S) = S.filter (fun e ↦ v ∈ e) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨hS h2, h1, h2⟩⟩
      rw [hfeq, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ e ∈ S, ∑ v : V, (if v ∈ e then (1 : ℕ) else 0) = 2 := by
      intro e he
      cases e using Sym2.ind with
      | _ u w =>
        have hne : u ≠ w := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hS he))
        have hfeq : (Finset.univ : Finset V).filter (fun v ↦ v ∈ s(u, w)) = {u, w} := by
          ext v; simp [Sym2.mem_iff]
        rw [← Finset.card_filter, hfeq, Finset.card_pair hne]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_le : ∑ v : V, (H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ H.edgeFinset \ cutEdges H A)).card ≤
      ∑ v : V, (H.edgeFinset.filter (fun e ↦ v ∈ e ∧ e ∈ cutEdges H A)).card :=
    Finset.sum_le_sum fun v _ ↦ hflip v
  rw [hsum_inc _ Finset.sdiff_subset, hsum_inc _ (cutEdges_subset_edgeFinset H A)] at hsum_le
  omega

/-- **Regime-3 Weighted Neighborhood-Cut Inequality:**
For every nonempty finite simple graph `H` on `n` vertices and every fractional triangle cover `c`,
there exists a vertex `v : V` whose neighborhood bipartition `N_H(v)` satisfies
`n² * |mono(N(v))| + 4 * |E(H)|² ≤ n² * |E(H)| + 6 * n * ∑ e ∈ E, commonDeg H e * c e`. -/
theorem exists_neighbor_cut_weighted_cover_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c) :
    ∃ v : V,
      ((Fintype.card V : ℝ) ^ 2) * ((H.edgeFinset \ cutEdges H (H.neighborFinset v)).card : ℝ) +
          4 * (H.edgeFinset.card : ℝ) ^ 2 ≤
        ((Fintype.card V : ℝ) ^ 2) * (H.edgeFinset.card : ℝ) +
          6 * (Fintype.card V : ℝ) * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e := by
  classical
  -- Step 1: Pick v minimizing |mono(N(v))|
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun u ↦ (H.edgeFinset \ cutEdges H (H.neighborFinset u)).card)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  have hmin_sum : Fintype.card V * (H.edgeFinset \ cutEdges H (H.neighborFinset v)).card ≤
      ∑ u : V, (H.edgeFinset \ cutEdges H (H.neighborFinset u)).card := by
    calc
      Fintype.card V * (H.edgeFinset \ cutEdges H (H.neighborFinset v)).card
          = ∑ _u : V, (H.edgeFinset \ cutEdges H (H.neighborFinset v)).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ u : V, (H.edgeFinset \ cutEdges H (H.neighborFinset u)).card :=
            Finset.sum_le_sum fun u _ ↦ hvmin u (Finset.mem_univ u)
  -- Step 2: Cauchy-Schwarz + Handshaking: 4 * |E|^2 ≤ n * ∑ deg(x)^2
  have hhand : ∑ x : V, H.degree x = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hCS_R : (∑ x : V, (H.degree x : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ x : V, ((H.degree x : ℝ)) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
      (f := fun x : V ↦ (H.degree x : ℝ))
  have hhand_R : ∑ x : V, (H.degree x : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast hhand
  have h4E2 : 4 * (H.edgeFinset.card : ℝ) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ x : V, ((H.degree x : ℝ)) ^ 2 := by
    rw [hhand_R] at hCS_R
    linarith
  -- Step 3: Combine exact identity with weighted common-degree cover inequality
  have hid_R : ∑ u : V, ((H.edgeFinset \ cutEdges H (H.neighborFinset u)).card : ℝ) +
      ∑ x : V, ((H.degree x : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) * (H.edgeFinset.card : ℝ) +
        2 * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) := by
    have h := sum_mono_neighbor_cut_eq H
    exact_mod_cast h
  have hmin_R : (Fintype.card V : ℝ) * ((H.edgeFinset \ cutEdges H (H.neighborFinset v)).card : ℝ) ≤
      ∑ u : V, ((H.edgeFinset \ cutEdges H (H.neighborFinset u)).card : ℝ) := by
    exact_mod_cast hmin_sum
  have hcov := sum_commonDeg_le_three_mul_weighted_cover H c hc
  have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hmul_id : (Fintype.card V : ℝ) *
        (∑ u : V, ((H.edgeFinset \ cutEdges H (H.neighborFinset u)).card : ℝ) +
          ∑ x : V, ((H.degree x : ℝ)) ^ 2) =
      ((Fintype.card V : ℝ) ^ 2) * (H.edgeFinset.card : ℝ) +
        2 * (Fintype.card V : ℝ) * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) := by
    rw [hid_R]; ring
  nlinarith

/-- **Unconditional Turán-Dense `< 6 ν_3^*(H)` Approximation (All of Regime 3):**
Every finite Turán-dense graph (`n² ≤ 4 |E(H)|`) and every fractional triangle cover `c`
has a bipartition `A` satisfying `n * |mono(A)| ≤ 6 * (n - 2) * ∑ e ∈ E, c e`. -/
theorem fractional_dbtl_six_approx_of_turan_dense {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hturan : (Fintype.card V) ^ 2 ≤ 4 * H.edgeFinset.card)
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c) :
    ∃ A : Finset V,
      (Fintype.card V : ℝ) * ((H.edgeFinset \ cutEdges H A).card : ℝ) ≤
        6 * ((Fintype.card V - 2 : ℕ) : ℝ) * ∑ e ∈ H.edgeFinset, c e := by
  by_cases hne : Nonempty V
  · have : Nonempty V := hne
    obtain ⟨v, hv⟩ := exists_neighbor_cut_weighted_cover_bound H c hc
    refine ⟨H.neighborFinset v, ?_⟩
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hturan_R : (Fintype.card V : ℝ) ^ 2 ≤ 4 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast hturan
    have hE_nonneg : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    have hE_dom : ((Fintype.card V : ℝ) ^ 2) * (H.edgeFinset.card : ℝ) ≤
        4 * (H.edgeFinset.card : ℝ) ^ 2 := by
      nlinarith
    have hwc_le : ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e ≤
        ((Fintype.card V - 2 : ℕ) : ℝ) * ∑ e ∈ H.edgeFinset, c e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast commonDeg_le_card_sub_two H he) (hc.1 e)
    nlinarith
  · refine ⟨∅, ?_⟩
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    simp [h0]

/-- **Exact Fractional DBTL for Turán-Dense Graphs with Max Codegree `≤ n / 3`:**
Every finite Turán-dense graph (`n² ≤ 4 |E(H)|`) in which every edge lies in at most `n / 3`
triangles satisfies exact Fractional DBTL `∃ A, |mono(A)| ≤ 2 * ∑ e ∈ E, c e` via a single
neighborhood cut. -/
theorem fractional_dbtl_of_turan_dense_codegree_le_third {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hturan : (Fintype.card V) ^ 2 ≤ 4 * H.edgeFinset.card)
    (hcodeg : ∀ e ∈ H.edgeFinset, 3 * commonDeg H e ≤ Fintype.card V)
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c) :
    ∃ A : Finset V,
      ((H.edgeFinset \ cutEdges H A).card : ℝ) ≤ 2 * ∑ e ∈ H.edgeFinset, c e := by
  by_cases hne : Nonempty V
  · have : Nonempty V := hne
    obtain ⟨v, hv⟩ := exists_neighbor_cut_weighted_cover_bound H c hc
    refine ⟨H.neighborFinset v, ?_⟩
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hturan_R : (Fintype.card V : ℝ) ^ 2 ≤ 4 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast hturan
    have hE_nonneg : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    have hwc_le : 3 * ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e ≤
        (Fintype.card V : ℝ) * ∑ e ∈ H.edgeFinset, c e := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hce : (3 : ℝ) * (commonDeg H e : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hcodeg e he
      have := mul_le_mul_of_nonneg_right hce (hc.1 e)
      linarith
    have hsq_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    nlinarith
  · refine ⟨∅, ?_⟩
    have he0 : H.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      cases e using Sym2.ind with
      | _ u _ => exact (hne ⟨u⟩).elim
    simp [he0]

/-- **Regime-3 Hybrid Random-Cut + Neighborhood-Cut Codegree Fractional DBTL Theorem:**
Every finite Turán-dense graph (`n² ≤ 4 |E(H)|`) with max codegree bound `D`
(`∀ e ∈ H.edgeFinset, commonDeg H e ≤ D`) satisfying `3 * n * D + n² ≤ 8 * |E(H)|`
(equivalently `Δ₂(H)/n ≤ (8 e - 1)/3`, covering up to `Δ₂/n ≤ 5/9` at `e = 1/3`,
`2/3` at `e = 3/8`, `11/15` at `e = 2/5`, and every complete graph `K_n`) satisfies
exact Fractional DBTL `∃ A, |mono(A)| ≤ 2 * ∑ e ∈ E, c e`. -/
theorem fractional_dbtl_of_codegree_density {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ)
    (hturan : (Fintype.card V) ^ 2 ≤ 4 * H.edgeFinset.card)
    (hD : ∀ e ∈ H.edgeFinset, commonDeg H e ≤ D)
    (hdens : 3 * Fintype.card V * D + (Fintype.card V) ^ 2 ≤ 8 * H.edgeFinset.card)
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c) :
    ∃ A : Finset V,
      ((H.edgeFinset \ cutEdges H A).card : ℝ) ≤ 2 * ∑ e ∈ H.edgeFinset, c e := by
  by_cases hrand : (H.edgeFinset.card : ℝ) ≤ 4 * ∑ e ∈ H.edgeFinset, c e
  · obtain ⟨A, hA⟩ := exists_cut_two_mul_mono_le_edges H
    have hA_R : 2 * ((H.edgeFinset \ cutEdges H A).card : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
      exact_mod_cast hA
    exact ⟨A, by linarith⟩
  · push Not at hrand
    by_cases hne : Nonempty V
    · have : Nonempty V := hne
      obtain ⟨v, hv⟩ := exists_neighbor_cut_weighted_cover_bound H c hc
      refine ⟨H.neighborFinset v, ?_⟩
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsq_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      have hE_nonneg : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
      have hS_nonneg : (0 : ℝ) ≤ ∑ e ∈ H.edgeFinset, c e :=
        Finset.sum_nonneg fun e _ ↦ hc.1 e
      have hwc_le : ∑ e ∈ H.edgeFinset, (commonDeg H e : ℝ) * c e ≤
          (D : ℝ) * ∑ e ∈ H.edgeFinset, c e := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun e he ↦ ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD e he) (hc.1 e)
      have hbase : ((Fintype.card V : ℝ) ^ 2) *
            ((H.edgeFinset \ cutEdges H (H.neighborFinset v)).card : ℝ) +
          4 * (H.edgeFinset.card : ℝ) ^ 2 ≤
          ((Fintype.card V : ℝ) ^ 2) * (H.edgeFinset.card : ℝ) +
            6 * (Fintype.card V : ℝ) * (D : ℝ) * ∑ e ∈ H.edgeFinset, c e := by
        nlinarith
      by_cases h3D : 3 * D ≤ Fintype.card V
      · have h3D_R : 3 * (D : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h3D
        have hturan_R : (Fintype.card V : ℝ) ^ 2 ≤ 4 * (H.edgeFinset.card : ℝ) := by
          exact_mod_cast hturan
        have hdom1 : 6 * (Fintype.card V : ℝ) * (D : ℝ) * ∑ e ∈ H.edgeFinset, c e ≤
            2 * ((Fintype.card V : ℝ) ^ 2) * ∑ e ∈ H.edgeFinset, c e := by
          have h1 : 6 * (Fintype.card V : ℝ) * (D : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 hS_nonneg
        nlinarith
      · have h3D_R : (Fintype.card V : ℝ) ≤ 3 * (D : ℝ) := by
          exact_mod_cast (Nat.le_of_not_ge h3D)
        have hdens_R : 3 * (Fintype.card V : ℝ) * (D : ℝ) + (Fintype.card V : ℝ) ^ 2 ≤
            8 * (H.edgeFinset.card : ℝ) := by
          exact_mod_cast hdens
        -- Since 3D - n ≥ 0 and 4 S ≤ E:
        -- 2 n (3D - n) S ≤ (n/2) (3D - n) E ≤ E (4 E - n^2)
        have hterm1 : 2 * (Fintype.card V : ℝ) * (3 * (D : ℝ) - (Fintype.card V : ℝ)) *
              (∑ e ∈ H.edgeFinset, c e) ≤
            (Fintype.card V : ℝ) * (3 * (D : ℝ) - (Fintype.card V : ℝ)) *
              (H.edgeFinset.card : ℝ) / 2 := by
          have hfac : 0 ≤ (Fintype.card V : ℝ) * (3 * (D : ℝ) - (Fintype.card V : ℝ)) := by
            nlinarith
          nlinarith
        have hterm2 : (Fintype.card V : ℝ) * (3 * (D : ℝ) - (Fintype.card V : ℝ)) *
              (H.edgeFinset.card : ℝ) / 2 ≤
            (H.edgeFinset.card : ℝ) * (4 * (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) ^ 2) := by
          have hlin : (Fintype.card V : ℝ) * (3 * (D : ℝ) - (Fintype.card V : ℝ)) ≤
              2 * (4 * (H.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) ^ 2) := by
            nlinarith
          nlinarith
        nlinarith
    · refine ⟨∅, ?_⟩
      have he0 : H.edgeFinset = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        cases e using Sym2.ind with
        | _ u _ => exact (hne ⟨u⟩).elim
      simp [he0]

/-! ### Part 5: Exact `λ`-Parameterized Fractional Mantel Family (`0 ≤ λ ≤ 3/2`) -/

/-- **Exact `λ`-Parameterized Fractional Mantel Family:**
For every finite simple graph `H` on `n` vertices, every fractional triangle cover `c`, and
every `lam ∈ [0, 3/2]`,
`|E(H)| - lam * ∑ e ∈ E, c e ≤ n * ((3 - lam) * n + (2 * lam - 3)) / 6`.
Recovers `|E(H)| ≤ n(n - 1)/2` at `lam = 0`, `|E(H)| - (3/2) ∑ c ≤ n²/4` at `lam = 3/2`,
and `|E(H)| - ∑ c ≤ n(2n - 1)/6` at `lam = 1`. -/
theorem fractional_mantel_family_exact {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam_hi : lam ≤ 3 / 2) :
    (H.edgeFinset.card : ℝ) - lam * (∑ e ∈ H.edgeFinset, c e) ≤
      (Fintype.card V : ℝ) * ((3 - lam) * (Fintype.card V : ℝ) + (2 * lam - 3)) / 6 := by
  classical
  by_cases hn2 : 2 ≤ Fintype.card V
  · let fE : Sym2 V → ℝ := fun e ↦ max 0 (1 - lam * c e)
    let w : V → V → ℝ := fun u v ↦ if H.Adj u v then fE s(u, v) else 0
    have hw_symm : ∀ u v : V, w u v = w v u := fun u v ↦ by
      dsimp only [w]
      by_cases h : H.Adj u v
      · have h' : H.Adj v u := h.symm
        simp only [h, h', ↓reduceIte]
        rw [Sym2.eq_swap]
      · have h' : ¬ H.Adj v u := fun hv ↦ h hv.symm
        simp only [h, h', ↓reduceIte]
    have hw_self : ∀ u : V, w u u = 0 := fun u ↦ by simp [w]
    have hw_nonneg : ∀ u v : V, 0 ≤ w u v := fun u v ↦ by
      dsimp only [w, fE]
      split_ifs
      · exact le_max_left _ _
      · exact le_refl 0
    have hw_le_one : ∀ u v : V, w u v ≤ 1 := fun u v ↦ by
      dsimp only [w, fE]
      split_ifs
      · exact max_le zero_le_one (by nlinarith [hc.1 s(u, v)])
      · exact zero_le_one
    -- Single-triple inequality: 3 (ab + bg + ga) ≤ (3 - lam) (a + b + g)
    have hw_triple : ∀ u v z : V, u ≠ v → u ≠ z → v ≠ z →
        3 * (w u v * w u z + w u v * w v z + w u z * w v z) ≤
          (3 - lam) * (w u v + w u z + w v z) := by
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
      by_cases h1 : a = 0 ∨ b = 0 ∨ g = 0
      · rcases h1 with h | h | h <;> rw [h] <;> nlinarith
      · push Not at h1
        rcases h1 with ⟨ha_ne, hb_ne, hg_ne⟩
        have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_ne)
        have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_ne)
        have hg_pos : 0 < g := lt_of_le_of_ne hg0 (Ne.symm hg_ne)
        have huv : H.Adj u v := by
          by_contra h; exact ha_ne (by simp [a, w, h])
        have huz : H.Adj u z := by
          by_contra h; exact hb_ne (by simp [b, w, h])
        have hvz : H.Adj v z := by
          by_contra h; exact hg_ne (by simp [g, w, h])
        have ha_eq : a = 1 - lam * c s(u, v) := by
          have hval : a = max 0 (1 - lam * c s(u, v)) := by simp [a, w, fE, huv]
          rw [hval] at ha_pos ⊢
          exact max_eq_right (le_of_lt ((lt_max_iff.mp ha_pos).resolve_left (lt_irrefl 0)))
        have hb_eq : b = 1 - lam * c s(u, z) := by
          have hval : b = max 0 (1 - lam * c s(u, z)) := by simp [b, w, fE, huz]
          rw [hval] at hb_pos ⊢
          exact max_eq_right (le_of_lt ((lt_max_iff.mp hb_pos).resolve_left (lt_irrefl 0)))
        have hg_eq : g = 1 - lam * c s(v, z) := by
          have hval : g = max 0 (1 - lam * c s(v, z)) := by simp [g, w, fE, hvz]
          rw [hval] at hg_pos ⊢
          exact max_eq_right (le_of_lt ((lt_max_iff.mp hg_pos).resolve_left (lt_irrefl 0)))
        have hcsum : 1 ≤ c s(u, v) + c s(u, z) + c s(v, z) := hc.2 u v z huv huz hvz
        have hsum_le : a + b + g ≤ 3 - lam := by
          rw [ha_eq, hb_eq, hg_eq]; nlinarith
        have hsq_id : 3 * (a * b + b * g + g * a) ≤ (a + b + g) ^ 2 := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - g), sq_nonneg (g - a)]
        nlinarith
    let d : V → ℝ := fun u ↦ ∑ v : V, w u v
    let S : ℝ := ∑ u : V, d u
    have hS_eq : S = 2 * ∑ e ∈ H.edgeFinset, fE e :=
      sum_ordered_adj_eq_two_mul_edge_sum H fE
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hw_nonneg u v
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
      rw [Finset.sum_filter]
      have hprod : ∑ t : V × V × V,
            (if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then w t.1 t.2.1 * w t.1 t.2.2 else 0) =
          ∑ u : V, ∑ v : V, ∑ z : V,
            (if u ≠ v ∧ u ≠ z ∧ v ≠ z then w u v * w u z else 0) := by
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
          ∑ z : V, (if u ≠ v ∧ u ≠ z ∧ v ≠ z then w u v else 0) =
            ((Fintype.card V - 2 : ℕ) : ℝ) * w u v := by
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
    have h9T3_le : 9 * T3 ≤ 3 * (3 - lam) * (((Fintype.card V : ℝ) - 2) * S) := by
      have h9eq : 9 * T3 = ∑ t ∈ triples,
          3 * (w t.1 t.2.1 * w t.1 t.2.2 + w t.1 t.2.1 * w t.2.1 t.2.2 + w t.1 t.2.2 * w t.2.1 t.2.2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← hT3_rot1, ← hT3_rot2]
        ring
      rw [h9eq]
      calc
        ∑ t ∈ triples,
            3 * (w t.1 t.2.1 * w t.1 t.2.2 + w t.1 t.2.1 * w t.2.1 t.2.2 + w t.1 t.2.2 * w t.2.1 t.2.2)
            ≤ ∑ t ∈ triples, (3 - lam) * (w t.1 t.2.1 + w t.1 t.2.2 + w t.2.1 t.2.2) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              rcases Finset.mem_filter.mp ht with ⟨_, h12, h13, h23⟩
              exact hw_triple t.1 t.2.1 t.2.2 h12 h13 h23
        _ = (3 - lam) * ((∑ t ∈ triples, w t.1 t.2.1) + (∑ t ∈ triples, w t.1 t.2.2) +
              ∑ t ∈ triples, w t.2.1 t.2.2) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = 3 * (3 - lam) * (((Fintype.card V : ℝ) - 2) * S) := by
              rw [hsingle_tri, hsingle_13, hsingle_23]; ring
    have hsum_d_sq_le : ∑ u : V, (d u) ^ 2 ≤
        (((3 - lam) * (Fintype.card V : ℝ) + (2 * lam - 3)) / 3) * S := by
      have hT3_le : T3 ≤ ((3 - lam) / 3) * (((Fintype.card V : ℝ) - 2) * S) := by linarith
      have : ∑ u : V, (d u) ^ 2 = (∑ u : V, ∑ v : V, (w u v) ^ 2) + T3 := hsum_d_sq_eq
      linarith
    have hCS : S ^ 2 ≤ (Fintype.card V : ℝ) * ∑ u : V, (d u) ^ 2 := by
      simpa [S] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := d)
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hS_sq_le : S ^ 2 ≤
        ((Fintype.card V : ℝ) * ((3 - lam) * (Fintype.card V : ℝ) + (2 * lam - 3)) / 3) * S := by
      calc
        S ^ 2 ≤ (Fintype.card V : ℝ) * ∑ u : V, (d u) ^ 2 := hCS
        _ ≤ (Fintype.card V : ℝ) *
              ((((3 - lam) * (Fintype.card V : ℝ) + (2 * lam - 3)) / 3) * S) :=
              mul_le_mul_of_nonneg_left hsum_d_sq_le hn_nonneg
        _ = ((Fintype.card V : ℝ) * ((3 - lam) * (Fintype.card V : ℝ) + (2 * lam - 3)) / 3) * S := by
              ring
    have hS_le : S ≤
        (Fintype.card V : ℝ) * ((3 - lam) * (Fintype.card V : ℝ) + (2 * lam - 3)) / 3 := by
      by_cases hS0 : S = 0
      · rw [hS0]
        have hn2_R : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
        have hinner_nonneg : 0 ≤ (3 - lam) * (Fintype.card V : ℝ) + (2 * lam - 3) := by nlinarith
        nlinarith
      · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
        nlinarith
    have hlin_le_fE : (H.edgeFinset.card : ℝ) - lam * (∑ e ∈ H.edgeFinset, c e) ≤
        ∑ e ∈ H.edgeFinset, fE e := by
      have hsum_lin : (H.edgeFinset.card : ℝ) - lam * (∑ e ∈ H.edgeFinset, c e) =
          ∑ e ∈ H.edgeFinset, (1 - lam * c e) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      rw [hsum_lin]
      exact Finset.sum_le_sum fun e _ ↦ le_max_right _ _
    linarith
  · have he0 : H.edgeFinset = ∅ := by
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
    have hn_le1 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases hn_le1 with h0 | h1
    · simp [h0]
    · rw [h1]; push_cast; linarith

/-- **Quadratic `λ`-Parameterized Fractional Mantel Bound (`0 ≤ λ ≤ 3/2`):**
`|E(H)| - lam * ∑ e ∈ E, c e ≤ ((3 - lam) / 6) * n²`. -/
theorem fractional_mantel_family_sq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam_hi : lam ≤ 3 / 2) :
    (H.edgeFinset.card : ℝ) - lam * (∑ e ∈ H.edgeFinset, c e) ≤
      ((3 - lam) / 6) * (Fintype.card V : ℝ) ^ 2 := by
  have h := fractional_mantel_family_exact H c hc lam hlam0 hlam_hi
  have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Unit-Slope Fractional Mantel Theorem (`λ = 1`):**
Every finite simple graph `H` and every fractional triangle cover `c` satisfy
`|E(H)| - ∑ e ∈ E, c e ≤ n² / 3` (asymptotically sharp on `K_n` and `T(n, 3)`). -/
theorem fractional_mantel_lambda_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → ℝ) (hc : IsFractionalTriangleCover H c) :
    (H.edgeFinset.card : ℝ) - (∑ e ∈ H.edgeFinset, c e) ≤
      ((Fintype.card V : ℝ) ^ 2) / 3 := by
  have h := fractional_mantel_family_sq H c hc 1 (by norm_num) (by norm_num)
  linarith

end Erdos167.Regime3Prep
