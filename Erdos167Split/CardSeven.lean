import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep
import Erdos167Split.IntegralPrep
import Erdos167Split.FurediPrep
import Erdos167Split.Regime3Prep

/-!
# Split-graph Tuza for clique part at most 7, and the dense-leaf equality criterion

Public theorems of the namespace `Erdos167.CardSeven`:

* `dbtl_of_card_eq_seven`, `dbtl_of_card_le_seven`: every graph `H` on `n ≤ 7` vertices with
  `2 * |E(H)| > C(n, 2)` satisfies `Erdos167.DBTLPrep.SatisfiesDBTL H`.
* `erdos_167_split_card_le_seven`: Tuza's inequality for every finite split graph with a split
  partition whose clique part has at most 7 vertices, stated with the definitions of
  `Erdos167Split/Definitions.lean`.
* `mono_deletion`, `dense_leaf_floor`, `dense_leaf_mono_le_packing`, `dense_leaf_equalities`,
  `dense_leaf_bound`, `dbtl_of_dense_leaf`, `dense_leaf_top_four`: if
  `4 * (m - 3 * ν₃) > (n - 1)^2 + 4`, then `ν₃` equals the triangle transversal number and the
  minimum number of monochromatic edges of a bipartition. `K₄` shows the constant `4` is needed.
* `cutEqIntegralPrep`, `dbtlEqIntegralPrep`, `dbtlEqFurediPrep`, `dbtlEqRegime3Prep`: the copies
  of `cutEdges` and `SatisfiesDBTL` in the supporting modules agree with those of
  `Erdos167Split/DBTLPrep.lean`.

The README lists all fourteen statements in plain mathematics.

Provenance: the file `Erdos167CardSeven.lean` of the development repository. The five import
lines were changed to the module names of this repository and this header comment was added.
Everything else is unchanged.
-/

open SimpleGraph
namespace Erdos167.CardSeven
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
open DBTLPrep (cutEdges SatisfiesDBTL)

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


private theorem memIntegral_mk_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) {u v : V} :
    s(u, v) ∈ IntegralPrep.cutEdges H A ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)) := by
  simp only [IntegralPrep.cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.lift_mk]


theorem cutEqIntegralPrep (A : Finset V) :
    IntegralPrep.cutEdges H A = cutEdges H A := by
  ext e
  induction e using Sym2.ind with
  | h x y => rw [memIntegral_mk_iff, mem_cutEdges_mk_iff]

theorem dbtlEqIntegralPrep : IntegralPrep.SatisfiesDBTL H = SatisfiesDBTL H := by
  unfold IntegralPrep.SatisfiesDBTL SatisfiesDBTL
  simp only [cutEqIntegralPrep]
  rfl

theorem dbtlEqFurediPrep : FurediPrep.SatisfiesDBTL H = SatisfiesDBTL H :=
  dbtlEqIntegralPrep H

theorem dbtlEqRegime3Prep : Regime3Prep.SatisfiesDBTL H = SatisfiesDBTL H :=
  dbtlEqIntegralPrep H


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


/- At level k, either a cut costs at most 2k−2 or there are k disjoint triangles.
The suffix on each step is the mask of forbidden edges, in lexicographic order
on pairs 01,02,...,56, low bit first. Test the final packing one edge at a time.
Each negative branch either exhibits a cut or calls an earlier step with more
forbidden edges, up to a permutation checked by its left inverse. Positive
branches supply the adjacency hypotheses for one of six packing templates. -/
private abbrev I := Fin 7

private noncomputable def reorder (p q : I → I) (h : ∀ i, q (p i) = i) : I ≃ I :=
  Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).2
    ⟨Function.LeftInverse.injective h, rfl⟩)

private theorem smallCut (f : I ≃ V) (A : Finset I) (D R : Finset (I × I)) (k : ℕ)
    (hc : R.card ≤ k)
    (hall : ∀ i j : I, i < j → (i ∈ A ↔ j ∈ A) → (i,j) ∈ D ∨ (i,j) ∈ R)
    (hd : ∀ e ∈ D, ¬ H.Adj (f e.1) (f e.2)) :
    ∃ B, (H.edgeFinset \ cutEdges H B).card ≤ k := by
  refine ⟨A.image f, le_trans ?_ hc⟩
  let g := fun e : I × I ↦ s(f e.1, f e.2)
  apply le_trans _ (Finset.card_image_le (s := R) (f := g))
  apply Finset.card_le_card
  have aux (i j : I) (lt : i < j) (adj : H.Adj (f i) (f j)) (he : i ∈ A ↔ j ∈ A) :
      s(f i, f j) ∈ R.image g :=
    Finset.mem_image.mpr ⟨(i,j), (hall i j lt he).resolve_left (fun h ↦ hd _ h adj), rfl⟩
  intro e he
  cases e using Sym2.ind with
  | h u v =>
    obtain ⟨i,rfl⟩ := f.surjective u
    obtain ⟨j,rfl⟩ := f.surjective v
    simp only [mem_monoEdges_mk_iff, Finset.mem_image, f.injective.eq_iff, exists_eq_right] at he
    have same : i ∈ A ↔ j ∈ A := by tauto
    rcases lt_or_gt_of_ne (show i ≠ j from fun h ↦ he.1.ne (congrArg f h)) with l | l
    · exact aux i j l he.1 same
    · rw [Sym2.eq_swap]
      exact aux j i l he.1.symm same.symm

omit [DecidableRel H.Adj] in
private theorem largePack (f : I ≃ V) (T : Finset (Finset I)) (k : ℕ)
    (hc : k ≤ T.card)
    (hp : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (s ∩ t).card ≤ 1)
    (ht : ∀ t ∈ T, H.IsNClique 3 (t.image f)) :
    k ≤ trianglePackingNumber H := by
  have hi : Function.Injective (fun t : Finset I ↦ t.image f) :=
    Finset.image_injective f.injective
  rw [← Finset.card_image_of_injective T hi] at hc
  apply hc.trans
  apply card_le_trianglePackingNumber
  constructor
  · intro s hs
    obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp hs
    exact ht t h
  · intro a ha b hb hn
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    rw [← Finset.image_inter _ _ f.injective, Finset.card_image_of_injective _ f.injective]
    exact hp s hs t ht (fun h ↦ hn (congrArg _ h))

private def Alternative (k : ℕ) : Prop :=
  (∃ A, (H.edgeFinset \ cutEdges H A).card ≤ 2*k-2) ∨ k ≤ trianglePackingNumber H

private theorem cut3_199 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  refine Or.inl (smallCut H f {4,5,6} {(0, 1),(0, 2),(0, 3),(1, 2),(1, 3)} {(2, 3),(4, 5),(4, 6),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h01
  · exact h02
  · exact h03
  · exact h12
  · exact h13

private theorem cut3_248 (f : I ≃ V)
    (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5)) (h06 : ¬ H.Adj (f 0) (f 6))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  refine Or.inl (smallCut H f {1,2,3} {(0, 4),(0, 5),(0, 6),(1, 2),(1, 3)} {(2, 3),(4, 5),(4, 6),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h04
  · exact h05
  · exact h06
  · exact h12
  · exact h13

private theorem cut3_2264 (f : I ≃ V)
    (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5)) (h12 : ¬ H.Adj (f 1) (f 2))
    (h13 : ¬ H.Adj (f 1) (f 3)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  refine Or.inl (smallCut H f {0,4,5} {(0, 4),(0, 5),(1, 2),(1, 3),(2, 3)} {(1, 6),(2, 6),(3, 6),(4, 5)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h04
  · exact h05
  · exact h12
  · exact h13
  · exact h23

private theorem cut3_2326 (f : I ≃ V)
    (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  refine Or.inl (smallCut H f {1,4,6} {(0, 2),(0, 3),(0, 5),(1, 4),(2, 3)} {(1, 6),(2, 5),(3, 5),(4, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h02
  · exact h03
  · exact h05
  · exact h14
  · exact h23

private theorem cut3_2416 (f : I ≃ V)
    (h05 : ¬ H.Adj (f 0) (f 5)) (h06 : ¬ H.Adj (f 0) (f 6)) (h12 : ¬ H.Adj (f 1) (f 2))
    (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  refine Or.inl (smallCut H f {0,5,6} {(0, 5),(0, 6),(1, 2),(1, 4),(2, 3)} {(1, 3),(2, 4),(3, 4),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h05
  · exact h06
  · exact h12
  · exact h14
  · exact h23

private theorem cut3_2840 (f : I ≃ V)
    (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5)) (h14 : ¬ H.Adj (f 1) (f 4))
    (h15 : ¬ H.Adj (f 1) (f 5)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  refine Or.inl (smallCut H f {2,3,6} {(0, 4),(0, 5),(1, 4),(1, 5),(2, 3)} {(0, 1),(2, 6),(3, 6),(4, 5)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h04
  · exact h05
  · exact h14
  · exact h15
  · exact h23

private theorem cut3_39456 (f : I ≃ V)
    (h06 : ¬ H.Adj (f 0) (f 6)) (h15 : ¬ H.Adj (f 1) (f 5)) (h23 : ¬ H.Adj (f 2) (f 3))
    (h24 : ¬ H.Adj (f 2) (f 4)) (h34 : ¬ H.Adj (f 3) (f 4))
    : Alternative H 3 := by
  refine Or.inl (smallCut H f {2,3,4} {(0, 6),(1, 5),(2, 3),(2, 4),(3, 4)} {(0, 1),(0, 5),(1, 6),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact h06
  · exact h15
  · exact h23
  · exact h24
  · exact h34

private theorem pack3_6875 (f : I ≃ V)
    (h01 : H.Adj (f 0) (f 1)) (h02 : H.Adj (f 0) (f 2)) (h04 : H.Adj (f 0) (f 4))
    (h05 : H.Adj (f 0) (f 5)) (h12 : H.Adj (f 1) (f 2)) (h13 : H.Adj (f 1) (f 3))
    (h15 : H.Adj (f 1) (f 5)) (h23 : H.Adj (f 2) (f 3)) (h24 : H.Adj (f 2) (f 4))
    : Alternative H 3 := by
  refine Or.inr (largePack H f {{0,1,5},{0,2,4},{1,2,3}} _ (by decide +kernel) (by decide +kernel) ?_)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · exact isNClique_three_triple h01 h05 h15
  · exact isNClique_three_triple h02 h04 h24
  · exact isNClique_three_triple h12 h13 h23

private theorem pack3_42047 (f : I ≃ V)
    (h01 : H.Adj (f 0) (f 1)) (h02 : H.Adj (f 0) (f 2)) (h03 : H.Adj (f 0) (f 3))
    (h04 : H.Adj (f 0) (f 4)) (h05 : H.Adj (f 0) (f 5)) (h06 : H.Adj (f 0) (f 6))
    (h16 : H.Adj (f 1) (f 6)) (h25 : H.Adj (f 2) (f 5)) (h34 : H.Adj (f 3) (f 4))
    : Alternative H 3 := by
  refine Or.inr (largePack H f {{0,1,6},{0,2,5},{0,3,4}} _ (by decide +kernel) (by decide +kernel) ?_)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · exact isNClique_three_triple h01 h06 h16
  · exact isNClique_three_triple h02 h05 h25
  · exact isNClique_three_triple h03 h04 h34

private theorem pack3_42419 (f : I ≃ V)
    (h01 : H.Adj (f 0) (f 1)) (h02 : H.Adj (f 0) (f 2)) (h05 : H.Adj (f 0) (f 5))
    (h06 : H.Adj (f 0) (f 6)) (h13 : H.Adj (f 1) (f 3)) (h14 : H.Adj (f 1) (f 4))
    (h16 : H.Adj (f 1) (f 6)) (h25 : H.Adj (f 2) (f 5)) (h34 : H.Adj (f 3) (f 4))
    : Alternative H 3 := by
  refine Or.inr (largePack H f {{0,1,6},{0,2,5},{1,3,4}} _ (by decide +kernel) (by decide +kernel) ?_)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · exact isNClique_three_triple h01 h06 h16
  · exact isNClique_three_triple h02 h05 h25
  · exact isNClique_three_triple h13 h14 h34

private theorem step3_6808 (f : I ≃ V)
    (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5)) (h13 : ¬ H.Adj (f 1) (f 3))
    (h15 : ¬ H.Adj (f 1) (f 5)) (h23 : ¬ H.Adj (f 2) (f 3)) (h24 : ¬ H.Adj (f 2) (f 4))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut3_2264 H ((reorder ![2,0,1,5,3,4,6] ![1,2,0,4,5,3,6] (by decide)).trans f) h23 h24 h01 h05 h15
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut3_2264 H ((reorder ![1,0,2,4,3,5,6] ![1,0,2,4,3,5,6] (by decide)).trans f) h13 h15 h02 h04 h24
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut3_2840 H ((reorder ![0,2,1,5,3,4,6] ![0,2,1,4,5,3,6] (by decide)).trans f) h03 h04 h23 h24 h15
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,2,5,4,6] ![0,1,3,2,5,4,6] (by decide)).trans f) h04 h06 h13 h15 (fun z ↦ h23 z.symm)
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2264 H ((reorder ![5,2,3,4,0,1,6] ![4,5,1,2,3,0,6] (by decide)).trans f) (fun z ↦ h05 z.symm) (fun z ↦ h15 z.symm) h23 h24 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2264 H ((reorder ![4,1,3,5,0,2,6] ![4,1,5,2,0,3,6] (by decide)).trans f) (fun z ↦ h04 z.symm) (fun z ↦ h24 z.symm) h13 h15 h35
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![5,2,3,6,4,0,1] ![5,6,1,2,4,0,3] (by decide)).trans f) (fun z ↦ h05 z.symm) (fun z ↦ h15 z.symm) h23 h24 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![3,0,4,5,1,2,6] ![1,4,5,0,2,3,6] (by decide)).trans f) (fun z ↦ h13 z.symm) (fun z ↦ h23 z.symm) h04 h05 h45
  exact pack3_42419 H ((reorder ![0,3,1,4,5,2,6] ![0,2,5,1,3,4,6] (by decide)).trans f) h03 h01 h02 h06 h34 h35 h36 h12 h45

private theorem step3_2396 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h01 h04 h05 h23 h14
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_2416 H f h05 h06 h12 h14 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2840 H f h04 h05 h14 h15 h23
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,3,5,2,4,6] ![1,0,4,2,5,3,6] (by decide)).trans f) h12 h14 h16 h03 h05
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2264 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h03 h05 h12 h14 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h03 h05 h23 h25 h14
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,3,5,2,4,6] ![1,0,4,2,5,3,6] (by decide)).trans f) h12 h14 h03 h05 h35
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![2,0,4,5,1,3,6] ![1,4,0,5,2,3,6] (by decide)).trans f) (fun z ↦ h12 z.symm) h23 h04 h05 h45
  exact pack3_42419 H ((reorder ![1,5,0,2,4,6,3] ![2,0,3,6,4,1,5] (by decide)).trans f) h15 (h01.symm) h16 h13 (h25.symm) (h45.symm) (h35.symm) h06 h24

private theorem step3_2389 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h03 : ¬ H.Adj (f 0) (f 3)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut3_2326 H f h02 h03 h05 h14 h23
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_2416 H f h05 h06 h12 h14 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,5,4,6] ![1,0,2,3,5,4,6] (by decide)).trans f) h12 h13 h14 h05 h23
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,2,0,5,3,4,6] ![2,0,1,4,5,3,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h15 h14 h23 h05
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2264 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h03 h05 h12 h14 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h03 h05 h23 h25 h14
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,6,4,3,5] ![0,1,2,5,4,6,3] (by decide)).trans f) h03 h05 h12 h14 h26
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,3,5,2,4,6] ![1,0,4,2,5,3,6] (by decide)).trans f) h12 h14 h03 h05 h35
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,4,2,3,1,5,6] ![0,4,2,3,1,5,6] (by decide)).trans f) h01 h05 (fun z ↦ h14 z.symm) h45 h23
  exact pack3_42419 H ((reorder ![2,5,0,1,3,6,4] ![2,3,0,4,6,1,5] (by decide)).trans f) h25 (h02.symm) h26 h24 (h15.symm) (h35.symm) (h45.symm) h06 h13

private theorem step3_2387 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut3_2326 H f h02 h03 h05 h14 h23
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h01 h04 h05 h23 h14
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,5,4,6] ![1,0,2,3,5,4,6] (by decide)).trans f) h12 h13 h14 h05 h23
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,2,0,5,3,4,6] ![2,0,1,4,5,3,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h15 h14 h23 h05
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2326 H ((reorder ![2,0,1,4,5,3,6] ![1,2,0,5,3,4,6] (by decide)).trans f) (fun z ↦ h12 z.symm) h24 h23 h05 h14
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2326 H ((reorder ![2,1,0,5,4,3,6] ![2,1,0,5,4,3,6] (by decide)).trans f) (fun z ↦ h02 z.symm) h25 h23 h14 h05
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2840 H ((reorder ![1,3,0,5,2,4,6] ![2,0,4,1,5,3,6] (by decide)).trans f) h12 h14 (fun z ↦ h23 z.symm) h34 h05
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,3,1,4,2,5,6] ![0,2,4,1,3,5,6] (by decide)).trans f) h02 h05 (fun z ↦ h23 z.symm) h35 h14
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,4,2,3,1,5,6] ![0,4,2,3,1,5,6] (by decide)).trans f) h01 h05 (fun z ↦ h14 z.symm) h45 h23
  exact pack3_6875 H ((reorder ![5,4,3,0,1,2,6] ![3,4,5,2,1,0,6] (by decide)).trans f) (h45.symm) (h35.symm) (h15.symm) (h25.symm) (h34.symm) (h04.symm) (h24.symm) (h03.symm) (h13.symm)

private theorem step3_219 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h05 : ¬ H.Adj (f 0) (f 5)) (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut3_199 H f h01 h02 h03 h12 h13
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_248 H f h04 h05 h06 h12 h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04 h12 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_199 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h01 h02 h05 h12 h15
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h02 h04 h05 h13 h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,3,1,2,4,5,6] ![0,2,3,1,4,5,6] (by decide)).trans f) h01 h02 h05 h34 h12
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,6,2,4,5] ![0,1,4,2,5,6,3] (by decide)).trans f) h04 h05 h13 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h04 h05 h45
  exact pack3_42419 H ((reorder ![3,4,0,1,5,6,2] ![2,3,6,0,1,4,5] (by decide)).trans f) h34 (h03.symm) h36 (h23.symm) (h14.symm) h45 (h24.symm) h06 h15

private theorem step3_2355 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h06 : ¬ H.Adj (f 0) (f 6)) (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut3_2326 H ((reorder ![0,1,2,3,4,6,5] ![0,1,2,3,4,6,5] (by decide)).trans f) h02 h03 h06 h14 h23
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,4,3,6,5] ![0,2,1,4,3,6,5] (by decide)).trans f) h01 h04 h06 h23 h14
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut3_2416 H f h05 h06 h12 h14 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h05 h06 h13 h14 (fun z ↦ h23 z.symm)
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2416 H ((reorder ![1,0,2,3,6,4,5] ![1,0,2,3,5,6,4] (by decide)).trans f) h14 h15 h02 h06 h23
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_2416 H ((reorder ![1,0,2,3,5,4,6] ![1,0,2,3,5,4,6] (by decide)).trans f) h14 h16 h02 h05 h23
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,1,2,6,4,5,3] ![0,1,2,6,4,5,3] (by decide)).trans f) h02 h06 h05 h14 h26
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2416 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h05 h06 h34 (fun z ↦ h23 z.symm) (fun z ↦ h14 z.symm)
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,3,1,4,2,5,6] ![0,2,4,1,3,5,6] (by decide)).trans f) h02 h05 (fun z ↦ h23 z.symm) h35 h14
  exact pack3_42419 H ((reorder ![3,1,0,2,6,4,5] ![2,1,3,0,5,6,4] (by decide)).trans f) (h13.symm) (h03.symm) h34 h35 h12 h16 h15 h04 h26

private theorem step3_125 (f : I ≃ V)
    (_h01 : ¬ H.Adj (f 0) (f 1)) (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h05 : ¬ H.Adj (f 0) (f 5)) (h06 : ¬ H.Adj (f 0) (f 6)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_248 H f h04 h05 h06 h12 h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut3_248 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h03 h05 h06 h12 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_248 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h03 h04 h06 h12 h15
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h03 h04 h05 h12 h16
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_248 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h04 h05 h06 (fun z ↦ h12 z.symm) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_248 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h03 h05 h06 (fun z ↦ h12 z.symm) h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,4,2,6,5] ![0,1,4,2,3,6,5] (by decide)).trans f) h03 h04 h06 h12 h34
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,6,2,5,4] ![0,1,4,2,6,5,3] (by decide)).trans f) h03 h06 h05 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,4,5,2,6,3] ![0,1,4,6,2,3,5] (by decide)).trans f) h04 h05 h06 h12 h45
  exact pack3_6875 H ((reorder ![1,3,4,2,5,6,0] ![6,0,3,1,2,4,5] (by decide)).trans f) h13 h14 h15 h16 h34 (h23.symm) h36 (h24.symm) h45

private theorem step3_95 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_199 H f h01 h02 h03 h12 h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04 h12 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_199 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h01 h02 h05 h12 h15
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h03 h04 h05 h12 h16
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_199 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h01 h03 (fun z ↦ h12 z.symm) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h02 h01 h04 (fun z ↦ h12 z.symm) h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,4,2,5,6] ![0,1,4,2,3,5,6] (by decide)).trans f) h03 h04 h05 h12 h34
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,3,1,2,6,5,4] ![0,2,3,1,6,5,4] (by decide)).trans f) h01 h02 h05 h36 h12
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,4,5,2,3,6] ![0,1,4,5,2,3,6] (by decide)).trans f) h04 h05 h03 h12 h45
  exact pack3_6875 H ((reorder ![1,3,4,2,5,6,0] ![6,0,3,1,2,4,5] (by decide)).trans f) h13 h14 h15 h16 h34 (h23.symm) h36 (h24.symm) h45

private theorem step3_2381 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut3_199 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04 h12 h14
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,4,3,6,5] ![0,2,1,4,3,6,5] (by decide)).trans f) h01 h04 h06 h23 h14
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_199 H ((reorder ![0,1,3,4,2,5,6] ![0,1,4,2,3,5,6] (by decide)).trans f) h01 h03 h04 h13 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,2,0,4,3,5,6] ![2,0,1,4,3,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h14 h15 h23 h04
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_199 H ((reorder ![1,4,0,2,3,5,6] ![2,0,3,4,1,5,6] (by decide)).trans f) h14 (fun z ↦ h01 z.symm) h12 (fun z ↦ h04 z.symm) (fun z ↦ h24 z.symm)
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2264 H ((reorder ![2,0,1,4,3,5,6] ![1,2,0,4,3,5,6] (by decide)).trans f) h23 h25 h01 h04 h14
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2264 H ((reorder ![2,0,1,4,3,6,5] ![1,2,0,4,3,6,5] (by decide)).trans f) h23 h26 h01 h04 h14
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2264 H ((reorder ![3,0,1,4,2,5,6] ![1,2,4,0,3,5,6] (by decide)).trans f) (fun z ↦ h23 z.symm) h35 h01 h04 h14
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![4,2,0,1,3,5,6] ![2,3,1,4,0,5,6] (by decide)).trans f) (fun z ↦ h04 z.symm) (fun z ↦ h14 z.symm) h45 h23 h01
  exact pack3_42419 H ((reorder ![2,5,0,1,3,6,4] ![2,3,0,4,6,1,5] (by decide)).trans f) h25 (h02.symm) h26 h24 (h15.symm) (h35.symm) (h45.symm) h06 h13

private theorem step3_470 (f : I ≃ V)
    (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3)) (h14 : ¬ H.Adj (f 1) (f 4))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut3_199 H f h01 h02 h03 h12 h13
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,5,6,2,3,4] ![1,0,4,5,6,2,3] (by decide)).trans f) h12 h13 h14 h05 h06
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,2,5,3,4,6] ![1,0,2,4,5,3,6] (by decide)).trans f) h13 h14 h16 h02 h05
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,5,4,6] ![1,0,2,3,5,4,6] (by decide)).trans f) h12 h13 h14 h05 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2264 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h03 h05 h12 h14 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,2,5,3,4,6] ![1,0,2,4,5,3,6] (by decide)).trans f) h13 h14 h02 h05 h25
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,6,4,3,5] ![0,1,2,5,4,6,3] (by decide)).trans f) h03 h05 h12 h14 h26
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,6,4,2,5] ![0,1,5,2,4,6,3] (by decide)).trans f) h02 h05 h13 h14 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,1,4,5,2,3,6] ![0,1,4,5,2,3,6] (by decide)).trans f) h02 h03 h12 h13 h45
  exact pack3_42419 H ((reorder ![6,2,0,4,5,1,3] ![2,5,1,6,3,4,0] (by decide)).trans f) (h26.symm) (h06.symm) (h16.symm) (h36.symm) h24 h25 h23 h01 h45

private theorem step3_222 (f : I ≃ V)
    (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h05 : ¬ H.Adj (f 0) (f 5)) (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut3_199 H f h01 h02 h03 h12 h13
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_248 H f h04 h05 h06 h12 h13
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h16 h04 h05
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h02 h04 h05 h13 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h02 h05 h04 h13 h25
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h04 h05 h12 h13 h26
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,6,2,4,5] ![0,1,4,2,5,6,3] (by decide)).trans f) h04 h05 h13 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h04 h05 h45
  exact pack3_42419 H ((reorder ![6,2,0,4,5,1,3] ![2,5,1,6,3,4,0] (by decide)).trans f) (h26.symm) (h06.symm) (h16.symm) (h36.symm) h24 h25 h23 h01 h45

private theorem step3_2319 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    (h04 : ¬ H.Adj (f 0) (f 4)) (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut3_199 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04 h12 h14
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_199 H ((reorder ![0,1,3,4,2,5,6] ![0,1,4,2,3,5,6] (by decide)).trans f) h01 h03 h04 h13 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,2,3,4,5,6] ![1,0,2,3,4,5,6] (by decide)).trans f) h14 h15 h02 h03 h23
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_2264 H ((reorder ![1,0,2,3,4,6,5] ![1,0,2,3,4,6,5] (by decide)).trans f) h14 h16 h02 h03 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,2,3,4,1,5,6] ![0,4,1,2,3,5,6] (by decide)).trans f) h02 h03 h04 h23 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2264 H ((reorder ![2,0,1,4,3,5,6] ![1,2,0,4,3,5,6] (by decide)).trans f) h23 h25 h01 h04 h14
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2264 H ((reorder ![2,0,1,4,3,6,5] ![1,2,0,4,3,6,5] (by decide)).trans f) h23 h26 h01 h04 h14
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2264 H ((reorder ![3,0,1,4,2,5,6] ![1,2,4,0,3,5,6] (by decide)).trans f) (fun z ↦ h23 z.symm) h35 h01 h04 h14
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![4,0,2,3,1,5,6] ![1,4,2,3,0,5,6] (by decide)).trans f) (fun z ↦ h14 z.symm) h45 h02 h03 h23
  exact pack3_6875 H ((reorder ![1,2,5,4,3,6,0] ![6,0,1,4,3,2,5] (by decide)).trans f) h12 h15 h13 h16 h25 h24 h26 (h45.symm) (h35.symm)

private theorem step3_2856 (f : I ≃ V)
    (h04 : ¬ H.Adj (f 0) (f 4)) (h06 : ¬ H.Adj (f 0) (f 6)) (h14 : ¬ H.Adj (f 1) (f 4))
    (h15 : ¬ H.Adj (f 1) (f 5)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,4,3,6,5] ![0,2,1,4,3,6,5] (by decide)).trans f) h01 h04 h06 h23 h14
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut3_2416 H ((reorder ![1,0,2,3,6,4,5] ![1,0,2,3,5,6,4] (by decide)).trans f) h14 h15 h02 h06 h23
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut3_2416 H ((reorder ![1,0,3,2,6,4,5] ![1,0,3,2,5,6,4] (by decide)).trans f) h14 h15 h03 h06 (fun z ↦ h23 z.symm)
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact cut3_2840 H f h04 h05 h14 h15 h23
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,3,5,4,6] ![0,1,2,3,5,4,6] (by decide)).trans f) h04 h06 h12 h15 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,2,5,4,6] ![0,1,3,2,5,4,6] (by decide)).trans f) h04 h06 h13 h15 (fun z ↦ h23 z.symm)
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_2840 H ((reorder ![0,1,2,3,4,6,5] ![0,1,2,3,4,6,5] (by decide)).trans f) h04 h06 h14 h16 h23
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2416 H ((reorder ![0,2,5,1,3,4,6] ![0,3,1,4,5,2,6] (by decide)).trans f) h04 h06 h25 h23 (fun z ↦ h15 z.symm)
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![1,2,6,0,3,4,5] ![3,0,1,4,5,6,2] (by decide)).trans f) h14 h15 h26 h23 (fun z ↦ h06 z.symm)
  exact pack3_6875 H ((reorder ![0,1,2,6,5,3,4] ![0,1,2,5,6,4,3] (by decide)).trans f) h01 h02 h05 h03 h12 h16 h13 h26 h25

private theorem step3_2353 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h05 : ¬ H.Adj (f 0) (f 5)) (h06 : ¬ H.Adj (f 0) (f 6))
    (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut3_2416 H f h05 h06 h12 h14 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h05 h06 h13 h14 (fun z ↦ h23 z.symm)
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,5,3,6,4] ![0,2,1,4,6,3,5] (by decide)).trans f) h01 h05 h06 h23 h15
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,6,3,5,4] ![0,2,1,4,6,5,3] (by decide)).trans f) h01 h06 h05 h23 h16
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2416 H ((reorder ![0,2,4,1,3,5,6] ![0,3,1,4,2,5,6] (by decide)).trans f) h05 h06 h24 h23 (fun z ↦ h14 z.symm)
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2416 H ((reorder ![2,0,1,4,6,3,5] ![1,2,0,5,3,6,4] (by decide)).trans f) h23 h25 h01 h06 h14
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![2,0,1,4,5,3,6] ![1,2,0,5,3,4,6] (by decide)).trans f) h23 h26 h01 h05 h14
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2416 H ((reorder ![3,0,1,4,6,2,5] ![1,2,5,0,3,6,4] (by decide)).trans f) (fun z ↦ h23 z.symm) h35 h01 h06 h14
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,4,2,3,1,5,6] ![0,4,2,3,1,5,6] (by decide)).trans f) h01 h05 (fun z ↦ h14 z.symm) h45 h23
  exact pack3_6875 H ((reorder ![1,2,5,4,3,6,0] ![6,0,1,4,3,2,5] (by decide)).trans f) h12 h15 h13 h16 h25 h24 h26 (h45.symm) (h35.symm)

private theorem step3_2388 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h05 : ¬ H.Adj (f 0) (f 5)) (h12 : ¬ H.Adj (f 1) (f 2))
    (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut3_2326 H f h02 h03 h05 h14 h23
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_2416 H f h05 h06 h12 h14 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,5,4,6] ![1,0,2,3,5,4,6] (by decide)).trans f) h12 h13 h14 h05 h23
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,3,5,2,4,6] ![1,0,4,2,5,3,6] (by decide)).trans f) h12 h14 h16 h03 h05
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2264 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h03 h05 h12 h14 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h03 h05 h23 h25 h14
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,6,4,3,5] ![0,1,2,5,4,6,3] (by decide)).trans f) h03 h05 h12 h14 h26
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![1,0,3,6,5,2,4] ![1,0,5,2,6,4,3] (by decide)).trans f) h12 h14 h03 h05 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact step3_6808 H ((reorder ![0,2,4,1,5,3,6] ![0,3,1,5,2,4,6] (by decide)).trans f) h05 h03 (fun z ↦ h12 z.symm) h23 (fun z ↦ h14 z.symm) h45
  exact pack3_42419 H ((reorder ![6,2,1,4,5,3,0] ![6,2,1,5,3,4,0] (by decide)).trans f) (h26.symm) (h16.symm) (h36.symm) (h06.symm) h24 h25 (h02.symm) h13 h45

private theorem step3_2323 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h14 : ¬ H.Adj (f 1) (f 4)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut3_2326 H f h02 h03 h05 h14 h23
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h01 h04 h05 h23 h14
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step3_2387 H f h01 h02 h05 h12 h14 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_2389 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h02 h05 h13 h14 (fun z ↦ h23 z.symm)
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,2,0,5,3,4,6] ![2,0,1,4,5,3,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h15 h14 h23 h05
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_2416 H ((reorder ![1,0,2,3,5,4,6] ![1,0,2,3,5,4,6] (by decide)).trans f) h14 h16 h02 h05 h23
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![2,0,1,4,5,3,6] ![1,2,0,5,3,4,6] (by decide)).trans f) h23 h26 h01 h05 h14
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2396 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h01 h02 h05 h34 (fun z ↦ h23 z.symm) (fun z ↦ h14 z.symm)
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,3,1,4,2,5,6] ![0,2,4,1,3,5,6] (by decide)).trans f) h02 h05 (fun z ↦ h23 z.symm) h35 h14
  exact pack3_42419 H ((reorder ![3,1,0,2,6,4,5] ![2,1,3,0,5,6,4] (by decide)).trans f) (h13.symm) (h03.symm) h34 h35 h12 h16 h15 h04 h26

private theorem step3_2249 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h04 : ¬ H.Adj (f 0) (f 4)) (h12 : ¬ H.Adj (f 1) (f 2))
    (h13 : ¬ H.Adj (f 1) (f 3)) (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut3_199 H ((reorder ![1,2,0,3,4,5,6] ![2,0,1,3,4,5,6] (by decide)).trans f) h12 (fun z ↦ h01 z.symm) h13 (fun z ↦ h02 z.symm) h23
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut3_199 H ((reorder ![1,3,0,2,4,5,6] ![2,0,3,1,4,5,6] (by decide)).trans f) h13 (fun z ↦ h01 z.symm) h12 (fun z ↦ h03 z.symm) (fun z ↦ h23 z.symm)
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_2264 H ((reorder ![0,1,2,3,4,6,5] ![0,1,2,3,4,6,5] (by decide)).trans f) h04 h06 h12 h13 h23
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,4,5,6] ![1,0,2,3,4,5,6] (by decide)).trans f) h12 h13 h15 h04 h23
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,4,6,5] ![1,0,2,3,4,6,5] (by decide)).trans f) h12 h13 h16 h04 h23
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2326 H ((reorder ![2,0,1,3,4,6,5] ![1,2,0,3,4,6,5] (by decide)).trans f) (fun z ↦ h12 z.symm) h23 h26 h04 h13
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2326 H ((reorder ![3,0,1,2,4,5,6] ![1,2,3,0,4,5,6] (by decide)).trans f) (fun z ↦ h13 z.symm) (fun z ↦ h23 z.symm) h35 h04 h12
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact cut3_39456 H ((reorder ![0,5,1,2,3,6,4] ![0,2,3,4,6,1,5] (by decide)).trans f) h04 h56 h12 h13 h23
  exact pack3_6875 H ((reorder ![0,5,6,1,2,3,4] ![0,3,4,5,6,1,2] (by decide)).trans f) h05 h06 h02 h03 h56 (h15.symm) (h35.symm) (h16.symm) (h26.symm)

private theorem step3_217 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact step3_219 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h14 h12 h13 h04 h05
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h16 h04 h05
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_2389 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h04 h05 h12 h13 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step3_2389 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h01 h05 h04 h12 h13 h25
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h04 h05 h12 h13 h26
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,6,2,4,5] ![0,1,4,2,5,6,3] (by decide)).trans f) h04 h05 h13 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h04 h05 h45
  by_cases h46 : H.Adj (f 4) (f 6)
  case neg => exact cut3_2416 H ((reorder ![1,0,4,6,5,2,3] ![1,0,5,6,2,4,3] (by decide)).trans f) h12 h13 h04 h05 h46
  exact pack3_6875 H ((reorder ![2,4,6,1,3,5,0] ![6,3,0,4,1,5,2] (by decide)).trans f) h24 h26 h23 h25 h46 (h14.symm) h45 (h16.symm) (h36.symm)

private theorem step3_218 (f : I ≃ V)
    (h02 : ¬ H.Adj (f 0) (f 2)) (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact step3_219 H f h01 h02 h04 h05 h12 h13
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_248 H f h04 h05 h06 h12 h13
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h16 h04 h05
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h02 h04 h05 h13 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h02 h05 h04 h13 h25
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h04 h05 h12 h13 h26
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,6,2,4,5] ![0,1,4,2,5,6,3] (by decide)).trans f) h04 h05 h13 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h04 h05 h45
  exact pack3_42419 H ((reorder ![6,2,0,4,5,1,3] ![2,5,1,6,3,4,0] (by decide)).trans f) (h26.symm) (h06.symm) (h16.symm) (h36.symm) h24 h25 h23 h01 h45

private theorem step3_124 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h06 : ¬ H.Adj (f 0) (f 6)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_248 H f h04 h05 h06 h12 h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut3_248 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h03 h05 h06 h12 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_248 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h03 h04 h06 h12 h15
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h03 h04 h05 h12 h16
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_248 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h04 h05 h06 (fun z ↦ h12 z.symm) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_248 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h03 h05 h06 (fun z ↦ h12 z.symm) h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,4,2,6,5] ![0,1,4,2,3,6,5] (by decide)).trans f) h03 h04 h06 h12 h34
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,6,2,5,4] ![0,1,4,2,6,5,3] (by decide)).trans f) h03 h06 h05 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,4,5,2,6,3] ![0,1,4,6,2,3,5] (by decide)).trans f) h04 h05 h06 h12 h45
  exact pack3_6875 H ((reorder ![1,3,4,2,5,6,0] ![6,0,3,1,2,4,5] (by decide)).trans f) h13 h14 h15 h16 h34 (h23.symm) h36 (h24.symm) h45

private theorem step3_93 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h05 : ¬ H.Adj (f 0) (f 5)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_95 H f h01 h02 h03 h04 h05 h12
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact step3_125 H f h01 h03 h04 h05 h06 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_219 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h03 h04 h05 h13 h12
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h03 h04 h05 h12 h16
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_248 H ((reorder ![0,2,1,6,3,4,5] ![0,2,1,4,5,6,3] (by decide)).trans f) h03 h04 h05 (fun z ↦ h12 z.symm) h26
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,4,2,5,6] ![0,1,4,2,3,5,6] (by decide)).trans f) h03 h04 h05 h12 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,5,2,4,6] ![0,1,4,2,5,3,6] (by decide)).trans f) h03 h05 h04 h12 h35
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact step3_2355 H ((reorder ![0,1,3,6,2,4,5] ![0,1,4,2,5,6,3] (by decide)).trans f) h01 h03 h04 h05 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,4,5,2,3,6] ![0,1,4,5,2,3,6] (by decide)).trans f) h04 h05 h03 h12 h45
  exact pack3_42419 H ((reorder ![6,3,0,4,5,2,1] ![2,6,5,1,3,4,0] (by decide)).trans f) (h36.symm) (h06.symm) (h26.symm) (h16.symm) h34 h35 (h13.symm) h02 h45

private theorem step3_206 (f : I ≃ V)
    (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut3_199 H f h01 h02 h03 h12 h13
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step3_222 H f h02 h03 h04 h05 h12 h13
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_470 H ((reorder ![0,1,2,3,5,4,6] ![0,1,2,3,5,4,6] (by decide)).trans f) h02 h03 h04 h12 h13 h15
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_199 H ((reorder ![2,3,0,1,4,5,6] ![2,3,0,1,4,5,6] (by decide)).trans f) h23 (fun z ↦ h02 z.symm) (fun z ↦ h12 z.symm) (fun z ↦ h03 z.symm) (fun z ↦ h13 z.symm)
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_2381 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h03 h04 (fun z ↦ h12 z.symm) h24 h13
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2381 H ((reorder ![0,3,1,2,4,5,6] ![0,2,3,1,4,5,6] (by decide)).trans f) h03 h02 h04 (fun z ↦ h13 z.symm) h34 h12
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2840 H ((reorder ![0,1,4,5,2,3,6] ![0,1,4,5,2,3,6] (by decide)).trans f) h02 h03 h12 h13 h45
  by_cases h46 : H.Adj (f 4) (f 6)
  case neg => exact cut3_2840 H ((reorder ![0,1,4,6,2,3,5] ![0,1,4,5,2,6,3] (by decide)).trans f) h02 h03 h12 h13 h46
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact cut3_2840 H ((reorder ![0,1,5,6,2,3,4] ![0,1,4,5,6,2,3] (by decide)).trans f) h02 h03 h12 h13 h56
  exact pack3_42419 H ((reorder ![5,4,0,2,3,1,6] ![2,5,3,4,1,0,6] (by decide)).trans f) (h45.symm) (h05.symm) (h15.symm) h56 (h24.symm) (h34.symm) h46 h01 h23

private theorem step3_203 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04 h12 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_219 H ((reorder ![1,0,2,4,3,5,6] ![1,0,2,4,3,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 h13 h15 h02 h04
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_199 H ((reorder ![1,2,0,3,4,5,6] ![2,0,1,3,4,5,6] (by decide)).trans f) h12 (fun z ↦ h01 z.symm) h13 (fun z ↦ h02 z.symm) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h02 h01 h04 (fun z ↦ h12 z.symm) h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2381 H ((reorder ![0,1,3,4,2,5,6] ![0,1,4,2,3,5,6] (by decide)).trans f) h01 h04 h02 h13 h12 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,3,1,2,5,4,6] ![0,2,3,1,5,4,6] (by decide)).trans f) h01 h02 h04 h35 h12
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,3,1,2,6,4,5] ![0,2,3,1,5,6,4] (by decide)).trans f) h01 h02 h04 h36 h12
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,4,0,2,5,3,6] ![2,0,3,5,1,4,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 h13 h45 h02
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,5,1,2,6,4,3] ![0,2,3,6,5,1,4] (by decide)).trans f) h01 h02 h04 h56 h12
  exact pack3_6875 H ((reorder ![3,5,4,1,2,6,0] ![6,3,4,0,2,1,5] (by decide)).trans f) h35 h34 (h23.symm) h36 (h45.symm) (h15.symm) h56 (h14.symm) (h24.symm)

private theorem step3_79 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    (h04 : ¬ H.Adj (f 0) (f 4)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04 h12 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_219 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h01 h02 h03 h04 h12 h15
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_199 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h01 h03 (fun z ↦ h12 z.symm) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_199 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h02 h01 h04 (fun z ↦ h12 z.symm) h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2319 H ((reorder ![0,1,3,4,2,5,6] ![0,1,4,2,3,5,6] (by decide)).trans f) h01 h03 h04 h02 h12 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,3,1,2,5,4,6] ![0,2,3,1,5,4,6] (by decide)).trans f) h01 h02 h04 h35 h12
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,3,1,2,6,4,5] ![0,2,3,1,5,6,4] (by decide)).trans f) h01 h02 h04 h36 h12
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,4,1,2,5,3,6] ![0,2,3,5,1,4,6] (by decide)).trans f) h01 h02 h03 h45 h12
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,5,1,2,6,4,3] ![0,2,3,6,5,1,4] (by decide)).trans f) h01 h02 h04 h56 h12
  exact pack3_6875 H ((reorder ![3,5,4,1,2,6,0] ![6,3,4,0,2,1,5] (by decide)).trans f) h35 h34 (h23.symm) h36 (h45.symm) (h15.symm) h56 (h14.symm) (h24.symm)

private theorem step3_2352 (f : I ≃ V)
    (h05 : ¬ H.Adj (f 0) (f 5)) (h06 : ¬ H.Adj (f 0) (f 6)) (h14 : ¬ H.Adj (f 1) (f 4))
    (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact step3_2353 H f h01 h05 h06 h14 h23
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_2353 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h02 h05 h06 h23 h14
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step3_2353 H ((reorder ![0,3,1,4,2,5,6] ![0,2,4,1,3,5,6] (by decide)).trans f) h03 h05 h06 (fun z ↦ h23 z.symm) h14
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step3_2353 H ((reorder ![0,4,2,3,1,5,6] ![0,4,2,3,1,5,6] (by decide)).trans f) h04 h05 h06 (fun z ↦ h14 z.symm) h23
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut3_2416 H f h05 h06 h12 h14 h23
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h05 h06 h13 h14 (fun z ↦ h23 z.symm)
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_2856 H ((reorder ![0,1,2,3,5,4,6] ![0,1,2,3,5,4,6] (by decide)).trans f) h05 h06 h15 h14 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut3_2416 H ((reorder ![0,2,4,1,3,5,6] ![0,3,1,4,2,5,6] (by decide)).trans f) h05 h06 h24 h23 (fun z ↦ h14 z.symm)
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step3_2856 H ((reorder ![0,2,1,4,5,3,6] ![0,2,1,5,3,4,6] (by decide)).trans f) h05 h06 h25 h23 h14
  exact pack3_6875 H ((reorder ![0,1,2,5,4,3,6] ![0,1,2,5,4,3,6] (by decide)).trans f) h01 h02 h04 h03 h12 h15 h13 h25 h24

private theorem step3_2321 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h05 : ¬ H.Adj (f 0) (f 5)) (h14 : ¬ H.Adj (f 1) (f 4))
    (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_2323 H f h01 h02 h05 h14 h23
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step3_2323 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h03 h05 h14 (fun z ↦ h23 z.symm)
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h01 h04 h05 h23 h14
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact step3_2353 H f h01 h05 h06 h14 h23
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step3_2323 H ((reorder ![1,0,2,3,5,4,6] ![1,0,2,3,5,4,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 h14 h05 h23
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,2,0,5,3,4,6] ![2,0,1,4,5,3,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h15 h14 h23 h05
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step3_2388 H ((reorder ![2,1,0,5,4,3,6] ![2,1,0,5,4,3,6] (by decide)).trans f) h25 h23 (fun z ↦ h01 z.symm) h14 h05
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![2,0,1,4,5,3,6] ![1,2,0,5,3,4,6] (by decide)).trans f) h23 h26 h01 h05 h14
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2388 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h01 h05 h34 (fun z ↦ h23 z.symm) (fun z ↦ h14 z.symm)
  exact pack3_42419 H ((reorder ![0,2,3,1,5,4,6] ![0,3,1,2,5,4,6] (by decide)).trans f) h02 h03 h04 h06 (h12.symm) h25 h26 h34 h15

private theorem step3_2248 (f : I ≃ V)
    (h04 : ¬ H.Adj (f 0) (f 4)) (h12 : ¬ H.Adj (f 1) (f 2)) (h13 : ¬ H.Adj (f 1) (f 3))
    (h23 : ¬ H.Adj (f 2) (f 3))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_2249 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h04 (fun z ↦ h12 z.symm) h23 h13
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step3_2249 H ((reorder ![0,3,1,2,4,5,6] ![0,2,3,1,4,5,6] (by decide)).trans f) h03 h04 (fun z ↦ h13 z.symm) (fun z ↦ h23 z.symm) h12
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_2264 H ((reorder ![0,1,2,3,4,6,5] ![0,1,2,3,4,6,5] (by decide)).trans f) h04 h06 h12 h13 h23
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,4,5,6] ![1,0,2,3,4,5,6] (by decide)).trans f) h12 h13 h15 h04 h23
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_2326 H ((reorder ![1,0,2,3,4,6,5] ![1,0,2,3,4,6,5] (by decide)).trans f) h12 h13 h16 h04 h23
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2326 H ((reorder ![2,0,1,3,4,6,5] ![1,2,0,3,4,6,5] (by decide)).trans f) (fun z ↦ h12 z.symm) h23 h26 h04 h13
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2326 H ((reorder ![3,0,1,2,4,5,6] ![1,2,3,0,4,5,6] (by decide)).trans f) (fun z ↦ h13 z.symm) (fun z ↦ h23 z.symm) h35 h04 h12
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact cut3_39456 H ((reorder ![0,5,1,2,3,6,4] ![0,2,3,4,6,1,5] (by decide)).trans f) h04 h56 h12 h13 h23
  exact pack3_6875 H ((reorder ![0,5,6,1,2,3,4] ![0,3,4,5,6,1,2] (by decide)).trans f) h05 h06 h02 h03 h56 (h15.symm) (h35.symm) (h16.symm) (h26.symm)

private theorem step3_216 (f : I ≃ V)
    (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5)) (h12 : ¬ H.Adj (f 1) (f 2))
    (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact step3_217 H f h01 h04 h05 h12 h13
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut3_248 H f h04 h05 h06 h12 h13
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h16 h04 h05
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_2264 H f h04 h05 h12 h13 h23
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h04 h05 h12 h13 h26
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut3_2416 H ((reorder ![0,1,3,6,2,4,5] ![0,1,4,2,5,6,3] (by decide)).trans f) h04 h05 h13 h12 h36
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2264 H ((reorder ![1,0,4,5,2,3,6] ![1,0,4,5,2,3,6] (by decide)).trans f) h12 h13 h04 h05 h45
  by_cases h46 : H.Adj (f 4) (f 6)
  case neg => exact cut3_2416 H ((reorder ![1,0,4,6,5,2,3] ![1,0,5,6,2,4,3] (by decide)).trans f) h12 h13 h04 h05 h46
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact cut3_2416 H ((reorder ![1,0,5,6,4,2,3] ![1,0,5,6,4,2,3] (by decide)).trans f) h12 h13 h05 h04 h56
  exact pack3_42047 H ((reorder ![6,0,2,4,5,3,1] ![1,6,2,5,3,4,0] (by decide)).trans f) (h06.symm) (h26.symm) (h46.symm) (h56.symm) (h36.symm) (h16.symm) h01 h23 h45

private theorem step3_92 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4)) (h05 : ¬ H.Adj (f 0) (f 5))
    (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_93 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h03 h04 h05 (fun z ↦ h12 z.symm)
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact step3_124 H f h03 h04 h05 h06 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_218 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h03 h04 h05 h13 h12
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut3_248 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h03 h04 h05 h12 h16
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact cut3_248 H ((reorder ![0,2,1,6,3,4,5] ![0,2,1,4,5,6,3] (by decide)).trans f) h03 h04 h05 (fun z ↦ h12 z.symm) h26
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,4,2,5,6] ![0,1,4,2,3,5,6] (by decide)).trans f) h03 h04 h05 h12 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,3,5,2,4,6] ![0,1,4,2,5,3,6] (by decide)).trans f) h03 h05 h04 h12 h35
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact step3_2353 H ((reorder ![0,3,1,2,6,4,5] ![0,2,3,1,5,6,4] (by decide)).trans f) h03 h04 h05 h36 h12
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,1,4,5,2,3,6] ![0,1,4,5,2,3,6] (by decide)).trans f) h04 h05 h03 h12 h45
  exact pack3_42419 H ((reorder ![6,3,0,4,5,2,1] ![2,6,5,1,3,4,0] (by decide)).trans f) (h36.symm) (h06.symm) (h26.symm) (h16.symm) h34 h35 (h13.symm) h02 h45

private theorem step3_77 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4))
    (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_79 H f h01 h02 h03 h04 h12
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step3_93 H f h01 h03 h04 h05 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_203 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h03 h04 h13 h12
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_217 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h01 h03 h04 h12 h15
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step3_206 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h01 h03 h04 (fun z ↦ h12 z.symm) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_206 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h01 h04 h03 (fun z ↦ h12 z.symm) h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step3_218 H ((reorder ![0,2,1,5,3,4,6] ![0,2,1,4,5,3,6] (by decide)).trans f) h01 h03 h04 (fun z ↦ h12 z.symm) h25
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2249 H ((reorder ![1,0,3,4,2,5,6] ![1,0,4,2,3,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 h03 h04 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step3_2323 H ((reorder ![0,1,3,5,2,4,6] ![0,1,4,2,5,3,6] (by decide)).trans f) h01 h03 h04 h12 h35
  exact pack3_6875 H ((reorder ![3,2,5,0,1,4,6] ![3,4,1,0,5,2,6] (by decide)).trans f) (h23.symm) h35 (h13.symm) h34 h25 (h02.symm) h24 (h05.symm) (h15.symm)

private theorem step3_202 (f : I ≃ V)
    (h02 : ¬ H.Adj (f 0) (f 2)) (h04 : ¬ H.Adj (f 0) (f 4)) (h12 : ¬ H.Adj (f 1) (f 2))
    (h13 : ¬ H.Adj (f 1) (f 3))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact step3_203 H f h01 h02 h04 h12 h13
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step3_206 H f h02 h03 h04 h12 h13
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step3_218 H f h02 h04 h05 h12 h13
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact step3_218 H ((reorder ![0,1,2,3,4,6,5] ![0,1,2,3,4,6,5] (by decide)).trans f) h02 h04 h06 h12 h13
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_218 H ((reorder ![1,0,2,4,3,5,6] ![1,0,2,4,3,5,6] (by decide)).trans f) h12 h13 h15 h02 h04
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step3_2249 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h04 (fun z ↦ h12 z.symm) h23 h13
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step3_2323 H ((reorder ![2,0,1,3,4,5,6] ![1,2,0,3,4,5,6] (by decide)).trans f) (fun z ↦ h02 z.symm) (fun z ↦ h12 z.symm) h25 h04 h13
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step3_2388 H ((reorder ![0,3,1,2,5,4,6] ![0,2,3,1,5,4,6] (by decide)).trans f) h02 h04 (fun z ↦ h13 z.symm) h35 h12
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact step3_2388 H ((reorder ![0,3,1,2,6,4,5] ![0,2,3,1,5,6,4] (by decide)).trans f) h02 h04 (fun z ↦ h13 z.symm) h36 h12
  exact pack3_6875 H ((reorder ![0,3,5,2,1,6,4] ![0,4,3,1,6,2,5] (by decide)).trans f) h03 h05 h01 h06 h35 (h23.symm) h36 (h25.symm) (h15.symm)

private theorem step3_71 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut3_199 H f h01 h02 h03 h12 h13
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_203 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h01 h02 h03 h12 h15
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut3_199 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h01 h03 (fun z ↦ h12 z.symm) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_203 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h02 h01 h03 (fun z ↦ h12 z.symm) h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2249 H ((reorder ![3,0,1,2,4,5,6] ![1,2,3,0,4,5,6] (by decide)).trans f) (fun z ↦ h03 z.symm) h34 h01 h02 h12
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step3_2249 H ((reorder ![3,0,1,2,5,4,6] ![1,2,3,0,5,4,6] (by decide)).trans f) (fun z ↦ h03 z.symm) h35 h01 h02 h12
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact cut3_2326 H ((reorder ![0,4,1,2,5,3,6] ![0,2,3,5,1,4,6] (by decide)).trans f) h01 h02 h03 h45 h12
  by_cases h46 : H.Adj (f 4) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,4,1,2,6,3,5] ![0,2,3,5,1,6,4] (by decide)).trans f) h01 h02 h03 h46 h12
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact cut3_2326 H ((reorder ![0,5,1,2,6,3,4] ![0,2,3,5,6,1,4] (by decide)).trans f) h01 h02 h03 h56 h12
  exact pack3_6875 H ((reorder ![4,5,3,1,2,6,0] ![6,3,4,2,0,1,5] (by decide)).trans f) h45 (h34.symm) (h24.symm) h46 (h35.symm) (h15.symm) h56 (h13.symm) (h23.symm)

private theorem step3_15 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    (h04 : ¬ H.Adj (f 0) (f 4))
    : Alternative H 3 := by
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step3_79 H f h01 h02 h03 h04 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_79 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h03 h02 h04 h13
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_93 H ((reorder ![0,1,5,2,3,4,6] ![0,1,3,4,5,2,6] (by decide)).trans f) h01 h02 h03 h04 h15
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact step3_93 H ((reorder ![0,1,6,2,3,4,5] ![0,1,3,4,5,6,2] (by decide)).trans f) h01 h02 h03 h04 h16
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step3_79 H ((reorder ![0,2,3,1,4,5,6] ![0,3,1,2,4,5,6] (by decide)).trans f) h02 h03 h01 h04 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_79 H ((reorder ![0,2,4,1,3,5,6] ![0,3,1,4,2,5,6] (by decide)).trans f) h02 h04 h01 h03 h24
  by_cases h26 : H.Adj (f 2) (f 6)
  case neg => exact step3_93 H ((reorder ![0,2,6,1,3,4,5] ![0,3,1,4,5,6,2] (by decide)).trans f) h02 h01 h03 h04 h26
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_79 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h03 h04 h01 h02 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step3_93 H ((reorder ![0,3,5,1,2,4,6] ![0,3,4,1,5,2,6] (by decide)).trans f) h03 h01 h02 h04 h35
  exact pack3_6875 H ((reorder ![1,2,3,4,5,6,0] ![6,0,1,2,3,4,5] (by decide)).trans f) h12 h13 h15 h16 h23 h24 h26 h34 h35

private theorem step3_76 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_77 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h03 h04 (fun z ↦ h12 z.symm)
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step3_92 H f h03 h04 h05 h12
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_216 H ((reorder ![0,1,2,5,3,4,6] ![0,1,2,4,5,3,6] (by decide)).trans f) h03 h04 h12 h15
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact step3_216 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h03 h04 h12 h16
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step3_216 H ((reorder ![0,2,1,5,3,4,6] ![0,2,1,4,5,3,6] (by decide)).trans f) h03 h04 (fun z ↦ h12 z.symm) h25
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2248 H ((reorder ![1,0,3,4,2,5,6] ![1,0,4,2,3,5,6] (by decide)).trans f) h12 h03 h04 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step3_2321 H ((reorder ![0,3,1,2,5,4,6] ![0,2,3,1,5,4,6] (by decide)).trans f) h03 h04 h35 h12
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact step3_2321 H ((reorder ![0,4,1,2,5,3,6] ![0,2,3,5,1,4,6] (by decide)).trans f) h04 h03 h45 h12
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact step3_2352 H ((reorder ![0,1,5,6,2,3,4] ![0,1,4,5,6,2,3] (by decide)).trans f) h03 h04 h12 h56
  exact pack3_42047 H ((reorder ![5,0,1,3,4,6,2] ![1,2,6,3,4,0,5] (by decide)).trans f) (h05.symm) (h15.symm) (h35.symm) (h45.symm) h56 (h25.symm) h02 h16 h34

private theorem step3_69 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h03 : ¬ H.Adj (f 0) (f 3)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_71 H f h01 h02 h03 h12
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step3_77 H f h01 h03 h04 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_71 H ((reorder ![1,0,3,2,4,5,6] ![1,0,3,2,4,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h13 h12 h03
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact step3_77 H ((reorder ![1,0,3,2,4,5,6] ![1,0,3,2,4,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 h14 h03
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_202 H ((reorder ![0,2,1,4,3,5,6] ![0,2,1,4,3,5,6] (by decide)).trans f) h01 h03 (fun z ↦ h12 z.symm) h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_202 H ((reorder ![1,3,0,4,2,5,6] ![2,0,4,1,3,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 (fun z ↦ h03 z.symm) h34
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact step3_2321 H ((reorder ![0,1,4,5,2,3,6] ![0,1,4,5,2,3,6] (by decide)).trans f) h01 h03 h12 h45
  by_cases h46 : H.Adj (f 4) (f 6)
  case neg => exact step3_2321 H ((reorder ![0,1,4,6,2,3,5] ![0,1,4,5,2,6,3] (by decide)).trans f) h01 h03 h12 h46
  by_cases h56 : H.Adj (f 5) (f 6)
  case neg => exact step3_2321 H ((reorder ![0,1,5,6,2,3,4] ![0,1,4,5,6,2,3] (by decide)).trans f) h01 h03 h12 h56
  exact pack3_42047 H ((reorder ![4,0,1,5,6,3,2] ![1,2,6,5,0,3,4] (by decide)).trans f) (h04.symm) (h14.symm) h45 h46 (h34.symm) (h24.symm) h02 h13 h56

private theorem step3_67 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step3_71 H f h01 h02 h03 h12
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact step3_71 H ((reorder ![0,1,2,6,3,4,5] ![0,1,2,4,5,6,3] (by decide)).trans f) h01 h02 h06 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_71 H ((reorder ![1,0,2,3,4,5,6] ![1,0,2,3,4,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 h13 h02
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_71 H ((reorder ![1,0,2,5,3,4,6] ![1,0,2,4,5,3,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12 h15 h02
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step3_71 H ((reorder ![2,0,1,3,4,5,6] ![1,2,0,3,4,5,6] (by decide)).trans f) (fun z ↦ h02 z.symm) (fun z ↦ h12 z.symm) h23 h01
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_71 H ((reorder ![2,0,1,4,3,5,6] ![1,2,0,4,3,5,6] (by decide)).trans f) (fun z ↦ h02 z.symm) (fun z ↦ h12 z.symm) h24 h01
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_2248 H ((reorder ![3,0,1,2,4,5,6] ![1,2,3,0,4,5,6] (by decide)).trans f) h34 h01 h02 h12
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step3_2248 H ((reorder ![3,0,1,2,5,4,6] ![1,2,3,0,5,4,6] (by decide)).trans f) h35 h01 h02 h12
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact step3_2248 H ((reorder ![3,0,1,2,6,4,5] ![1,2,3,0,5,6,4] (by decide)).trans f) h36 h01 h02 h12
  exact pack3_42047 H ((reorder ![3,0,1,2,4,5,6] ![1,2,3,0,4,5,6] (by decide)).trans f) (h03.symm) (h13.symm) (h23.symm) h34 h35 h36 h06 h15 h24

private theorem step3_7 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    : Alternative H 3 := by
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step3_15 H f h01 h02 h03 h04
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact step3_15 H ((reorder ![0,1,2,3,6,4,5] ![0,1,2,3,5,6,4] (by decide)).trans f) h01 h02 h03 h06
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step3_71 H f h01 h02 h03 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_71 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h03 h02 h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact step3_77 H ((reorder ![0,1,4,2,3,5,6] ![0,1,3,4,2,5,6] (by decide)).trans f) h01 h02 h03 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_77 H ((reorder ![0,1,5,2,3,4,6] ![0,1,3,4,5,2,6] (by decide)).trans f) h01 h02 h03 h15
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step3_71 H ((reorder ![0,2,3,1,4,5,6] ![0,3,1,2,4,5,6] (by decide)).trans f) h02 h03 h01 h23
  by_cases h45 : H.Adj (f 4) (f 5)
  case neg => exact step3_92 H ((reorder ![0,4,5,1,2,3,6] ![0,3,4,5,1,2,6] (by decide)).trans f) h01 h02 h03 h45
  by_cases h46 : H.Adj (f 4) (f 6)
  case neg => exact step3_92 H ((reorder ![0,4,6,1,2,3,5] ![0,3,4,5,1,6,2] (by decide)).trans f) h01 h02 h03 h46
  exact pack3_42419 H ((reorder ![4,1,0,2,3,6,5] ![2,1,3,4,0,6,5] (by decide)).trans f) (h14.symm) (h04.symm) h46 h45 h12 h13 h15 h06 h23

private theorem step3_68 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact step3_69 H f h01 h03 h12
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_69 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h03 (fun z ↦ h12 z.symm)
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step3_76 H f h03 h04 h12
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step3_76 H ((reorder ![0,1,2,3,5,4,6] ![0,1,2,3,5,4,6] (by decide)).trans f) h03 h05 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_69 H ((reorder ![1,3,0,2,4,5,6] ![2,0,3,1,4,5,6] (by decide)).trans f) h13 h12 (fun z ↦ h03 z.symm)
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact step3_76 H ((reorder ![1,0,3,2,4,5,6] ![1,0,3,2,4,5,6] (by decide)).trans f) h12 h14 h03
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_76 H ((reorder ![1,0,3,2,5,4,6] ![1,0,3,2,5,4,6] (by decide)).trans f) h12 h15 h03
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_76 H ((reorder ![2,0,3,1,4,5,6] ![1,3,0,2,4,5,6] (by decide)).trans f) (fun z ↦ h12 z.symm) h24 h03
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_76 H ((reorder ![3,1,2,0,4,5,6] ![3,1,2,0,4,5,6] (by decide)).trans f) (fun z ↦ h03 z.symm) h34 h12
  exact pack3_6875 H ((reorder ![0,1,4,3,2,5,6] ![0,1,4,3,2,5,6] (by decide)).trans f) h01 h04 h02 h05 h14 h13 h15 (h34.symm) (h24.symm)

private theorem step3_3 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2))
    : Alternative H 3 := by
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step3_7 H f h01 h02 h03
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step3_7 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step3_67 H f h01 h02 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_69 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h02 h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact step3_69 H ((reorder ![0,1,4,2,3,5,6] ![0,1,3,4,2,5,6] (by decide)).trans f) h01 h02 h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_69 H ((reorder ![0,1,5,2,3,4,6] ![0,1,3,4,5,2,6] (by decide)).trans f) h01 h02 h15
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_69 H ((reorder ![0,2,4,1,3,5,6] ![0,3,1,4,2,5,6] (by decide)).trans f) h02 h01 h24
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_76 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h01 h02 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step3_76 H ((reorder ![0,3,5,1,2,4,6] ![0,3,4,1,5,2,6] (by decide)).trans f) h01 h02 h35
  exact pack3_6875 H ((reorder ![1,3,4,0,2,5,6] ![3,0,4,1,2,5,6] (by decide)).trans f) h13 h14 h12 h15 h34 (h03.symm) h35 (h04.symm) (h24.symm)

private theorem step3_1 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1))
    : Alternative H 3 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_3 H f h01 h02
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step3_3 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h03
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step3_3 H ((reorder ![0,1,4,2,3,5,6] ![0,1,3,4,2,5,6] (by decide)).trans f) h01 h04
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step3_3 H ((reorder ![0,1,5,2,3,4,6] ![0,1,3,4,5,2,6] (by decide)).trans f) h01 h05
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step3_3 H ((reorder ![1,0,2,3,4,5,6] ![1,0,2,3,4,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_3 H ((reorder ![1,0,3,2,4,5,6] ![1,0,3,2,4,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h13
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step3_68 H ((reorder ![0,2,3,1,4,5,6] ![0,3,1,2,4,5,6] (by decide)).trans f) h01 h23
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step3_68 H ((reorder ![0,2,5,1,3,4,6] ![0,3,1,4,5,2,6] (by decide)).trans f) h01 h25
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step3_68 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h01 h34
  exact pack3_6875 H ((reorder ![0,2,3,1,4,5,6] ![0,3,1,2,4,5,6] (by decide)).trans f) h02 h03 h04 h05 h23 (h12.symm) h25 (h13.symm) h34

private theorem step3_0 (f : I ≃ V)
    : Alternative H 3 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact step3_1 H f h01
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step3_1 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step3_1 H ((reorder ![0,4,1,2,3,5,6] ![0,2,3,4,1,5,6] (by decide)).trans f) h04
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step3_1 H ((reorder ![0,5,1,2,3,4,6] ![0,2,3,4,5,1,6] (by decide)).trans f) h05
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step3_1 H ((reorder ![1,2,0,3,4,5,6] ![2,0,1,3,4,5,6] (by decide)).trans f) h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step3_1 H ((reorder ![1,3,0,2,4,5,6] ![2,0,3,1,4,5,6] (by decide)).trans f) h13
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step3_1 H ((reorder ![1,5,0,2,3,4,6] ![2,0,3,4,5,1,6] (by decide)).trans f) h15
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step3_1 H ((reorder ![2,3,0,1,4,5,6] ![2,3,0,1,4,5,6] (by decide)).trans f) h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step3_1 H ((reorder ![2,4,0,1,3,5,6] ![2,3,0,4,1,5,6] (by decide)).trans f) h24
  exact pack3_6875 H f h01 h02 h04 h05 h12 h13 h15 h23 h24

private theorem cut4_7 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h03 : ¬ H.Adj (f 0) (f 3))
    : Alternative H 4 := by
  refine Or.inl (smallCut H f {4,5,6} {(0, 1),(0, 2),(0, 3)} {(1, 2),(1, 3),(2, 3),(4, 5),(4, 6),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact h01
  · exact h02
  · exact h03

private theorem cut4_67 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 4 := by
  refine Or.inl (smallCut H f {0,1,2} {(0, 1),(0, 2),(1, 2)} {(3, 4),(3, 5),(3, 6),(4, 5),(4, 6),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact h01
  · exact h02
  · exact h12

private theorem cut4_69 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h03 : ¬ H.Adj (f 0) (f 3)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 4 := by
  refine Or.inl (smallCut H f {4,5,6} {(0, 1),(0, 3),(1, 2)} {(0, 2),(1, 3),(2, 3),(4, 5),(4, 6),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact h01
  · exact h03
  · exact h12

private theorem cut4_76 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h04 : ¬ H.Adj (f 0) (f 4)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 4 := by
  refine Or.inl (smallCut H f {0,3,4} {(0, 3),(0, 4),(1, 2)} {(1, 5),(1, 6),(2, 5),(2, 6),(3, 4),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact h03
  · exact h04
  · exact h12

private theorem pack4_44287 (f : I ≃ V)
    (h01 : H.Adj (f 0) (f 1)) (h02 : H.Adj (f 0) (f 2)) (h03 : H.Adj (f 0) (f 3))
    (h04 : H.Adj (f 0) (f 4)) (h05 : H.Adj (f 0) (f 5)) (h06 : H.Adj (f 0) (f 6))
    (h12 : H.Adj (f 1) (f 2)) (h13 : H.Adj (f 1) (f 3)) (h16 : H.Adj (f 1) (f 6))
    (h23 : H.Adj (f 2) (f 3)) (h25 : H.Adj (f 2) (f 5)) (h34 : H.Adj (f 3) (f 4))
    : Alternative H 4 := by
  refine Or.inr (largePack H f {{0,1,6},{0,2,5},{0,3,4},{1,2,3}} _ (by decide +kernel) (by decide +kernel) ?_)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · exact isNClique_three_triple h01 h06 h16
  · exact isNClique_three_triple h02 h05 h25
  · exact isNClique_three_triple h03 h04 h34
  · exact isNClique_three_triple h12 h13 h23

private theorem pack4_111582 (f : I ≃ V)
    (h02 : H.Adj (f 0) (f 2)) (h03 : H.Adj (f 0) (f 3)) (h04 : H.Adj (f 0) (f 4))
    (h05 : H.Adj (f 0) (f 5)) (h12 : H.Adj (f 1) (f 2)) (h13 : H.Adj (f 1) (f 3))
    (h14 : H.Adj (f 1) (f 4)) (h15 : H.Adj (f 1) (f 5)) (h24 : H.Adj (f 2) (f 4))
    (h25 : H.Adj (f 2) (f 5)) (h34 : H.Adj (f 3) (f 4)) (h35 : H.Adj (f 3) (f 5))
    : Alternative H 4 := by
  refine Or.inr (largePack H f {{0,2,4},{0,3,5},{1,2,5},{1,3,4}} _ (by decide +kernel) (by decide +kernel) ?_)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · exact isNClique_three_triple h02 h04 h24
  · exact isNClique_three_triple h03 h05 h35
  · exact isNClique_three_triple h12 h15 h25
  · exact isNClique_three_triple h13 h14 h34

private theorem step4_68 (f : I ≃ V)
    (h03 : ¬ H.Adj (f 0) (f 3)) (h12 : ¬ H.Adj (f 1) (f 2))
    : Alternative H 4 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut4_69 H f h01 h03 h12
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut4_69 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02 h03 (fun z ↦ h12 z.symm)
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact cut4_76 H f h03 h04 h12
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact cut4_76 H ((reorder ![0,1,2,3,5,4,6] ![0,1,2,3,5,4,6] (by decide)).trans f) h03 h05 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut4_69 H ((reorder ![1,3,0,2,4,5,6] ![2,0,3,1,4,5,6] (by decide)).trans f) h13 h12 (fun z ↦ h03 z.symm)
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut4_76 H ((reorder ![1,0,3,2,4,5,6] ![1,0,3,2,4,5,6] (by decide)).trans f) h12 h14 h03
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut4_76 H ((reorder ![1,0,3,2,5,4,6] ![1,0,3,2,5,4,6] (by decide)).trans f) h12 h15 h03
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut4_69 H ((reorder ![2,3,0,1,4,5,6] ![2,3,0,1,4,5,6] (by decide)).trans f) h23 (fun z ↦ h12 z.symm) (fun z ↦ h03 z.symm)
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut4_76 H ((reorder ![2,0,3,1,4,5,6] ![1,3,0,2,4,5,6] (by decide)).trans f) (fun z ↦ h12 z.symm) h24 h03
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut4_76 H ((reorder ![2,0,3,1,5,4,6] ![1,3,0,2,5,4,6] (by decide)).trans f) (fun z ↦ h12 z.symm) h25 h03
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut4_76 H ((reorder ![3,1,2,0,4,5,6] ![3,1,2,0,4,5,6] (by decide)).trans f) (fun z ↦ h03 z.symm) h34 h12
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut4_76 H ((reorder ![3,1,2,0,5,4,6] ![3,1,2,0,5,4,6] (by decide)).trans f) (fun z ↦ h03 z.symm) h35 h12
  exact pack4_111582 H ((reorder ![0,3,1,2,4,5,6] ![0,2,3,1,4,5,6] (by decide)).trans f) h01 h02 h04 h05 (h13.symm) (h23.symm) h34 h35 h14 h15 h24 h25

private theorem step4_3 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1)) (h02 : ¬ H.Adj (f 0) (f 2))
    : Alternative H 4 := by
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut4_7 H f h01 h02 h03
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact cut4_7 H ((reorder ![0,1,2,4,3,5,6] ![0,1,2,4,3,5,6] (by decide)).trans f) h01 h02 h04
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut4_67 H f h01 h02 h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut4_69 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h02 h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut4_69 H ((reorder ![0,1,4,2,3,5,6] ![0,1,3,4,2,5,6] (by decide)).trans f) h01 h02 h14
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut4_69 H ((reorder ![0,1,6,2,3,4,5] ![0,1,3,4,5,6,2] (by decide)).trans f) h01 h02 h16
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact cut4_69 H ((reorder ![0,2,3,1,4,5,6] ![0,3,1,2,4,5,6] (by decide)).trans f) h02 h01 h23
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut4_69 H ((reorder ![0,2,4,1,3,5,6] ![0,3,1,4,2,5,6] (by decide)).trans f) h02 h01 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut4_69 H ((reorder ![0,2,5,1,3,4,6] ![0,3,1,4,5,2,6] (by decide)).trans f) h02 h01 h25
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut4_76 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h01 h02 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut4_76 H ((reorder ![0,3,5,1,2,4,6] ![0,3,4,1,5,2,6] (by decide)).trans f) h01 h02 h35
  by_cases h36 : H.Adj (f 3) (f 6)
  case neg => exact cut4_76 H ((reorder ![0,3,6,1,2,4,5] ![0,3,4,1,5,6,2] (by decide)).trans f) h01 h02 h36
  exact pack4_44287 H ((reorder ![3,1,2,4,0,5,6] ![4,1,2,0,3,5,6] (by decide)).trans f) (h13.symm) (h23.symm) h34 (h03.symm) h35 h36 h12 h14 h16 h24 h25 (h04.symm)

private theorem step4_1 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1))
    : Alternative H 4 := by
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step4_3 H f h01 h02
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step4_3 H ((reorder ![0,1,3,2,4,5,6] ![0,1,3,2,4,5,6] (by decide)).trans f) h01 h03
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step4_3 H ((reorder ![0,1,4,2,3,5,6] ![0,1,3,4,2,5,6] (by decide)).trans f) h01 h04
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step4_3 H ((reorder ![0,1,5,2,3,4,6] ![0,1,3,4,5,2,6] (by decide)).trans f) h01 h05
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step4_3 H ((reorder ![1,0,2,3,4,5,6] ![1,0,2,3,4,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step4_3 H ((reorder ![1,0,3,2,4,5,6] ![1,0,3,2,4,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact step4_3 H ((reorder ![1,0,4,2,3,5,6] ![1,0,3,4,2,5,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact step4_3 H ((reorder ![1,0,5,2,3,4,6] ![1,0,3,4,5,2,6] (by decide)).trans f) (fun z ↦ h01 z.symm) h15
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact step4_68 H ((reorder ![0,2,4,1,3,5,6] ![0,3,1,4,2,5,6] (by decide)).trans f) h01 h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step4_68 H ((reorder ![0,2,5,1,3,4,6] ![0,3,1,4,5,2,6] (by decide)).trans f) h01 h25
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step4_68 H ((reorder ![0,3,4,1,2,5,6] ![0,3,4,1,2,5,6] (by decide)).trans f) h01 h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact step4_68 H ((reorder ![0,3,5,1,2,4,6] ![0,3,4,1,5,2,6] (by decide)).trans f) h01 h35
  exact pack4_111582 H f h02 h03 h04 h05 h12 h13 h14 h15 h24 h25 h34 h35

private theorem step4_0 (f : I ≃ V)
    : Alternative H 4 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact step4_1 H f h01
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact step4_1 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact step4_1 H ((reorder ![0,3,1,2,4,5,6] ![0,2,3,1,4,5,6] (by decide)).trans f) h03
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact step4_1 H ((reorder ![0,4,1,2,3,5,6] ![0,2,3,4,1,5,6] (by decide)).trans f) h04
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact step4_1 H ((reorder ![0,5,1,2,3,4,6] ![0,2,3,4,5,1,6] (by decide)).trans f) h05
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact step4_1 H ((reorder ![0,6,1,2,3,4,5] ![0,2,3,4,5,6,1] (by decide)).trans f) h06
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact step4_1 H ((reorder ![1,2,0,3,4,5,6] ![2,0,1,3,4,5,6] (by decide)).trans f) h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact step4_1 H ((reorder ![1,3,0,2,4,5,6] ![2,0,3,1,4,5,6] (by decide)).trans f) h13
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact step4_1 H ((reorder ![1,6,0,2,3,4,5] ![2,0,3,4,5,6,1] (by decide)).trans f) h16
  by_cases h23 : H.Adj (f 2) (f 3)
  case neg => exact step4_1 H ((reorder ![2,3,0,1,4,5,6] ![2,3,0,1,4,5,6] (by decide)).trans f) h23
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact step4_1 H ((reorder ![2,5,0,1,3,4,6] ![2,3,0,4,5,1,6] (by decide)).trans f) h25
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact step4_1 H ((reorder ![3,4,0,1,2,5,6] ![2,3,4,0,1,5,6] (by decide)).trans f) h34
  exact pack4_44287 H f h01 h02 h03 h04 h05 h06 h12 h13 h16 h23 h25 h34

private theorem cut5_1 (f : I ≃ V)
    (h01 : ¬ H.Adj (f 0) (f 1))
    : Alternative H 5 := by
  refine Or.inl (smallCut H f {0,1,2} {(0, 1)} {(0, 2),(1, 2),(3, 4),(3, 5),(3, 6),(4, 5),(4, 6),(5, 6)} _ (by decide) (by decide) ?_)
  intro e he
  simp only [Finset.mem_singleton] at he
  rcases he with rfl
  · exact h01

private theorem pack5_112639 (f : I ≃ V)
    (h01 : H.Adj (f 0) (f 1)) (h02 : H.Adj (f 0) (f 2)) (h03 : H.Adj (f 0) (f 3))
    (h04 : H.Adj (f 0) (f 4)) (h05 : H.Adj (f 0) (f 5)) (h06 : H.Adj (f 0) (f 6))
    (h12 : H.Adj (f 1) (f 2)) (h13 : H.Adj (f 1) (f 3)) (h14 : H.Adj (f 1) (f 4))
    (h15 : H.Adj (f 1) (f 5)) (h16 : H.Adj (f 1) (f 6)) (h24 : H.Adj (f 2) (f 4))
    (h25 : H.Adj (f 2) (f 5)) (h34 : H.Adj (f 3) (f 4)) (h35 : H.Adj (f 3) (f 5))
    : Alternative H 5 := by
  refine Or.inr (largePack H f {{0,1,6},{0,2,4},{0,3,5},{1,2,5},{1,3,4}} _ (by decide +kernel) (by decide +kernel) ?_)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  · exact isNClique_three_triple h01 h06 h16
  · exact isNClique_three_triple h02 h04 h24
  · exact isNClique_three_triple h03 h05 h35
  · exact isNClique_three_triple h12 h15 h25
  · exact isNClique_three_triple h13 h14 h34

private theorem step5_0 (f : I ≃ V)
    : Alternative H 5 := by
  by_cases h01 : H.Adj (f 0) (f 1)
  case neg => exact cut5_1 H f h01
  by_cases h02 : H.Adj (f 0) (f 2)
  case neg => exact cut5_1 H ((reorder ![0,2,1,3,4,5,6] ![0,2,1,3,4,5,6] (by decide)).trans f) h02
  by_cases h03 : H.Adj (f 0) (f 3)
  case neg => exact cut5_1 H ((reorder ![0,3,1,2,4,5,6] ![0,2,3,1,4,5,6] (by decide)).trans f) h03
  by_cases h04 : H.Adj (f 0) (f 4)
  case neg => exact cut5_1 H ((reorder ![0,4,1,2,3,5,6] ![0,2,3,4,1,5,6] (by decide)).trans f) h04
  by_cases h05 : H.Adj (f 0) (f 5)
  case neg => exact cut5_1 H ((reorder ![0,5,1,2,3,4,6] ![0,2,3,4,5,1,6] (by decide)).trans f) h05
  by_cases h06 : H.Adj (f 0) (f 6)
  case neg => exact cut5_1 H ((reorder ![0,6,1,2,3,4,5] ![0,2,3,4,5,6,1] (by decide)).trans f) h06
  by_cases h12 : H.Adj (f 1) (f 2)
  case neg => exact cut5_1 H ((reorder ![1,2,0,3,4,5,6] ![2,0,1,3,4,5,6] (by decide)).trans f) h12
  by_cases h13 : H.Adj (f 1) (f 3)
  case neg => exact cut5_1 H ((reorder ![1,3,0,2,4,5,6] ![2,0,3,1,4,5,6] (by decide)).trans f) h13
  by_cases h14 : H.Adj (f 1) (f 4)
  case neg => exact cut5_1 H ((reorder ![1,4,0,2,3,5,6] ![2,0,3,4,1,5,6] (by decide)).trans f) h14
  by_cases h15 : H.Adj (f 1) (f 5)
  case neg => exact cut5_1 H ((reorder ![1,5,0,2,3,4,6] ![2,0,3,4,5,1,6] (by decide)).trans f) h15
  by_cases h16 : H.Adj (f 1) (f 6)
  case neg => exact cut5_1 H ((reorder ![1,6,0,2,3,4,5] ![2,0,3,4,5,6,1] (by decide)).trans f) h16
  by_cases h24 : H.Adj (f 2) (f 4)
  case neg => exact cut5_1 H ((reorder ![2,4,0,1,3,5,6] ![2,3,0,4,1,5,6] (by decide)).trans f) h24
  by_cases h25 : H.Adj (f 2) (f 5)
  case neg => exact cut5_1 H ((reorder ![2,5,0,1,3,4,6] ![2,3,0,4,5,1,6] (by decide)).trans f) h25
  by_cases h34 : H.Adj (f 3) (f 4)
  case neg => exact cut5_1 H ((reorder ![3,4,0,1,2,5,6] ![2,3,4,0,1,5,6] (by decide)).trans f) h34
  by_cases h35 : H.Adj (f 3) (f 5)
  case neg => exact cut5_1 H ((reorder ![3,5,0,1,2,4,6] ![2,3,4,0,5,1,6] (by decide)).trans f) h35
  exact pack5_112639 H f h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h24 h25 h34 h35

theorem dbtl_of_card_eq_seven (hn : Fintype.card V = 7)
    (hd : Nat.choose 7 2 < 2 * H.edgeFinset.card) : SatisfiesDBTL H := by
  by_cases hp : trianglePackingNumber H ≤ 1
  · rw [← dbtlEqIntegralPrep]
    exact IntegralPrep.dbtl_of_nu_le_one H (by rwa [hn])
      (fun _ h ↦ (card_le_trianglePackingNumber h).trans hp)
  let f : I ≃ V := Fintype.equivOfCardEq (by rw [hn]; rfl)
  obtain ⟨P,hP,hc⟩ := exists_max_trianglePacking H
  rcases step3_0 H f with ⟨A,hA⟩ | h3
  · exact ⟨A,P,hP,by omega⟩
  rcases step4_0 H f with ⟨A,hA⟩ | h4
  · exact ⟨A,P,hP,by omega⟩
  rcases step5_0 H f with ⟨A,hA⟩ | h5
  · exact ⟨A,P,hP,by omega⟩
  obtain ⟨A,hA⟩ := smallCut H f {0,1,2} ∅
    {(0,1),(0,2),(1,2),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)} 9
    (by decide) (by decide) (by simp)
  exact ⟨A,P,hP,by omega⟩

theorem dbtl_of_card_le_seven (hn : Fintype.card V ≤ 7)
    (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card) : SatisfiesDBTL H := by
  rcases hn.eq_or_lt with h | h
  · exact dbtl_of_card_eq_seven H h (by rwa [h] at hd)
  exact DBTLPrep.dbtl_of_card_le_six H (by omega) hd

theorem erdos_167_split_card_le_seven {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (K : Finset W) (hK : K.card ≤ 7)
    (hKc : G.IsClique (K : Set W)) (hIi : G.IsIndepSet (K : Set W)ᶜ) (k : ℕ)
    (hk : ∀ T, SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    SimpleGraph.CanBeMadeTriangleFree G (2 * k) := by
  classical
  exact DBTLPrep.split_graph_tuza_of_dbtl G K hKc hIi
    (fun F _ hd ↦ dbtl_of_card_le_seven F (by rwa [Fintype.card_coe])
      (by rwa [Fintype.card_coe])) k hk

/- Delete all packed edges. To find a common neighbour of u,v other than w,
fold row u into row v of the bipartite adjacency matrix. In the absence of
such a neighbour only the entry in column w may require another slot. -/
open DBTLPrep (cliquePairs)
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
private theorem edgeFinset_deleteEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset (Sym2 V))
    [DecidableRel (H.deleteEdges (S : Set (Sym2 V))).Adj] :
    (H.deleteEdges (S : Set (Sym2 V))).edgeFinset = H.edgeFinset \ S := by
  ext e
  cases e using Sym2.ind with
  | _ u v =>
    simp [SimpleGraph.mem_edgeFinset]

private theorem common (A : Finset V)
    (hc : ∀ {x y}, H.Adj x y → (x ∈ A ↔ y ∉ A))
    (hm : (Fintype.card V - 1)^2 + 4 < 4 * H.edgeFinset.card)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v) (w : V) :
    ∃ z, H.Adj u z ∧ H.Adj v z ∧ z ≠ w := by
  by_contra! h
  let R := (A.erase u) ×ˢ Aᶜ
  let g := fun p : V × V ↦ if p.1 = v ∧ H.Adj u p.2 then s(u,p.2) else s(p.1,p.2)
  have aux {x y : V} (ha : H.Adj x y) (hx : x ∈ A) :
      s(x,y) ∈ insert s(v,w) (R.image g) := by
    have hy := Finset.mem_compl.mpr ((hc ha).mp hx)
    by_cases hxu : x = u
    · subst x
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(v,y), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm,hv⟩,hy⟩,
          by simp [g,ha]⟩)
    by_cases hb : x = v ∧ H.Adj u y
    · obtain ⟨rfl,hay⟩ := hb
      rw [h y hay ha]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(x,y), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxu,hx⟩,hy⟩, by simp [g, hb]⟩)
  have sub : H.edgeFinset ⊆ insert s(v,w) (R.image g) := by
    intro e he
    cases e using Sym2.ind with
    | h x y =>
      have ha : H.Adj x y := mem_edgeFinset.mp he
      by_cases hx : x ∈ A
      · exact aux ha hx
      rw [Sym2.eq_swap (a := x) (b := y)]
      exact aux ha.symm ((hc ha.symm).mpr hx)
  have bound := (Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  have hs : (A.erase u).card + Aᶜ.card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_erase_of_mem hu]
    have := Finset.card_le_univ A
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨u,hu⟩)
    omega
  rw [← hs] at hm
  unfold R at bound
  rw [Finset.card_product] at bound
  zify at bound hm
  nlinarith [sq_nonneg (((A.erase u).card : ℤ) - Aᶜ.card)]

private theorem commonSame (A : Finset V)
    (hc : ∀ {x y}, H.Adj x y → (x ∈ A ↔ y ∉ A))
    (hm : (Fintype.card V - 1)^2 + 4 < 4 * H.edgeFinset.card)
    {u v : V} (hs : u ∈ A ↔ v ∈ A) (hne : u ≠ v) (w : V) :
    ∃ z, H.Adj u z ∧ H.Adj v z ∧ z ≠ w := by
  by_cases hu : u ∈ A
  · exact common H A hc hm hu (hs.mp hu) hne w
  exact common H Aᶜ (fun {x y} h ↦ by
    simp only [Finset.mem_compl]; exact not_congr (hc h)) hm
    (Finset.mem_compl.mpr hu) (Finset.mem_compl.mpr (mt hs.mpr hu)) hne w

private def used (P : Finset (Finset V)) := P.biUnion DBTLPrep.cliquePairs

omit [Fintype V] [DecidableRel H.Adj] in
private theorem appendTri {P : Finset (Finset V)} (hp : H.IsTrianglePacking P)
    {t : Finset V} (ht : H.IsNClique 3 t)
    (hs : ∀ s ∈ P, (t ∩ s).card ≤ 1) :
    H.IsTrianglePacking (insert t P) ∧ (insert t P).card = P.card + 1 := by
  have hn : t ∉ P := fun h ↦ by
    have := hs t h
    rw [Finset.inter_self, ht.card_eq] at this
    omega
  refine ⟨⟨?_,?_⟩,Finset.card_insert_of_notMem hn⟩
  · intro s h
    rcases Finset.mem_insert.mp h with rfl | h
    exacts [ht,hp.1 s h]
  rw [Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hp.2,fun s h _ ↦ ⟨hs s h, by rw [Finset.inter_comm]; exact hs s h⟩⟩

omit [Fintype V] [DecidableRel H.Adj] in
private theorem leaveFree {P : Finset (Finset V)} (hp : H.IsTrianglePacking P)
    (hc : P.card = trianglePackingNumber H) [Fintype V] :
    (H.deleteEdges (used P : Set (Sym2 V))).CliqueFree 3 := by
  intro t ht
  have hs : ∀ s ∈ P, (t ∩ s).card ≤ 1 := by
    intro s h
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [Finset.mem_inter] at ha hb
    by_contra hn
    exact (deleteEdges_adj.mp (ht.isClique ha.1 hb.1 hn)).2
      (Finset.mem_biUnion.mpr ⟨s,h,(mem_cliquePairs_mk_iff s).mpr ⟨ha.2,hb.2,hn⟩⟩)
  obtain ⟨h,c⟩ := appendTri H hp (ht.mono (H.deleteEdges_le _)) hs
  have := card_le_trianglePackingNumber h
  omega

omit [Fintype V] [DecidableRel H.Adj] in
private theorem fresh {P : Finset (Finset V)} (hp : H.IsTrianglePacking P)
    {t : Finset V} (ht : t ∈ P) {a b z : V} (ha : a ∈ t) (hb : b ∈ t)
    (haz : (H.deleteEdges (used P : Set (Sym2 V))).Adj a z)
    (hbz : (H.deleteEdges (used P : Set (Sym2 V))).Adj b z) :
    ∀ q ∈ P.erase t, ({a,b,z} ∩ q : Finset V).card ≤ 1 := by
  intro q hq
  obtain ⟨hn,h⟩ := Finset.mem_erase.mp hq
  by_cases hz : z ∈ q
  · have aux {x : V} (hx : (H.deleteEdges (used P : Set (Sym2 V))).Adj x z) : x ∉ q :=
      fun hq ↦ (deleteEdges_adj.mp hx).2 (Finset.mem_biUnion.mpr
        ⟨q,h,(mem_cliquePairs_mk_iff q).mpr ⟨hq,hz,hx.ne⟩⟩)
    apply le_trans (Finset.card_le_card (t := {z}) ?_) (by simp)
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    exact hx.1.resolve_left (fun e ↦ aux haz (e ▸ hx.2)) |>.resolve_left
      (fun e ↦ aux hbz (e ▸ hx.2))
  apply le_trans (Finset.card_le_card ?_) (hp.2 ht h hn.symm)
  intro x hx
  obtain ⟨hx,hq⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_inter.mpr ⟨?_,hq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  exacts [ha,hb,(hz hq).elim]

private theorem splitTri {P : Finset (Finset V)} (hp : H.IsTrianglePacking P)
    (hc : P.card = trianglePackingNumber H) (A : Finset V)
    (hcut : ∀ {x y}, (H.deleteEdges (used P : Set (Sym2 V))).Adj x y → (x ∈ A ↔ y ∉ A))
    (hm : (Fintype.card V - 1)^2 + 4 <
      4 * (H.deleteEdges (used P : Set (Sym2 V))).edgeFinset.card)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : {a,b,c} ∈ P) (hs : a ∈ A ↔ b ∈ A) (hr : a ∈ A ↔ c ∈ A) : False := by
  let F := H.deleteEdges (used P : Set (Sym2 V))
  obtain ⟨x,hax,hbx,_⟩ := commonSame F A hcut hm hs hab a
  obtain ⟨y,hay,hcy,hxy⟩ := commonSame F A hcut hm hr hac x
  have ab := (hp.1 _ ht).isClique (by simp) (by simp) hab
  have ac := (hp.1 _ ht).isClique (by simp) (by simp) hac
  have pe : H.IsTrianglePacking (P.erase {a,b,c}) :=
    ⟨fun t h ↦ hp.1 _ (Finset.mem_of_mem_erase h), hp.2.mono (Finset.erase_subset _ _)⟩
  obtain ⟨px,cx⟩ := appendTri H pe
    (isNClique_three_triple ab (deleteEdges_adj.mp hax).1 (deleteEdges_adj.mp hbx).1)
    (fresh H hp ht (by simp) (by simp) hax hbx)
  have both : ({a,c,y} ∩ {a,b,x} : Finset V).card ≤ 1 := by
    have hby : b ≠ y := fun e ↦ by
      subst y
      have := hcut hay
      tauto
    have hcx : c ≠ x := fun e ↦ by
      subst x
      have := hcut hax
      tauto
    apply le_trans (Finset.card_le_card (t := {a}) ?_) (by simp)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    grind
  have hy : ∀ t ∈ insert {a,b,x} (P.erase {a,b,c}), ({a,c,y} ∩ t : Finset V).card ≤ 1 := by
    intro t h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact both
    exact fresh H hp ht (by simp) (by simp) hay hcy t h
  obtain ⟨py,cy⟩ := appendTri H px
    (isNClique_three_triple ac (deleteEdges_adj.mp hay).1 (deleteEdges_adj.mp hcy).1) hy
  have := card_le_trianglePackingNumber py
  rw [Finset.card_erase_of_mem ht] at cx
  omega

private theorem monoOne (A : Finset V) {a b c : V}
    (hs : (a ∈ A ↔ b ∈ A) → (a ∈ A ↔ c ∈ A) → False) :
    (cliquePairs {a,b,c} ∩ (H.edgeFinset \ cutEdges H A)).card ≤ 1 := by
  have aux (e : Sym2 V) (he : e ∈ cliquePairs {a,b,c} ∩ (H.edgeFinset \ cutEdges H A)) :
      (e = s(a,b) ∧ (a ∈ A ↔ b ∈ A)) ∨ (e = s(a,c) ∧ (a ∈ A ↔ c ∈ A)) ∨
      (e = s(b,c) ∧ (b ∈ A ↔ c ∈ A)) := by
    cases e using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_inter, mem_cliquePairs_mk_iff, mem_monoEdges_mk_iff,
        Finset.mem_insert, Finset.mem_singleton] at he
      simp only [Sym2.eq_iff]
      grind
  apply Finset.card_le_one.mpr
  intro e he g hg
  have h := aux e he
  have j := aux g hg
  grind

theorem dense_leaf_floor {P : Finset (Finset V)} (hp : H.IsTrianglePacking P)
    (hc : P.card = trianglePackingNumber H)
    (hm : (Fintype.card V - 1)^2 + 4 < 4 * (H.edgeFinset.card - 3 * P.card)) :
    ∃ A, (H.edgeFinset \ cutEdges H A).card ≤ P.card := by
  classical
  let F := H.deleteEdges (used P : Set (Sym2 V))
  have hs : (used P).card ≤ 3 * P.card := by
    apply Finset.card_biUnion_le.trans
    calc
      _ = ∑ _t ∈ P, 3 := Finset.sum_congr rfl fun t ht ↦ by
        rw [card_cliquePairs, (hp.1 _ ht).card_eq]; rfl
      _ = 3 * P.card := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
    exact le_rfl
  have hF : (Fintype.card V - 1)^2 + 4 < 4 * F.edgeFinset.card := by
    rw [show F.edgeFinset = H.edgeFinset \ used P from edgeFinset_deleteEdges_eq H (used P)]
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.edgeFinset) (s₂ := used P))
    have := Finset.card_sdiff_add_card_inter H.edgeFinset (used P)
    omega
  have bip : ∃ A, F.edgeFinset \ cutEdges F A = ∅ := by
    by_contra! h
    exact (not_le.mpr hF) (IntegralPrep.four_mul_edges_le_of_cliqueFree_three_not_bipartite F
      (leaveFree H hp hc) (fun A ↦ by rw [cutEqIntegralPrep]; exact (h A).ne_empty))
  obtain ⟨A,hA⟩ := bip
  have hcut : ∀ {x y}, F.Adj x y → (x ∈ A ↔ y ∉ A) := by
    intro x y h
    have hh := Finset.sdiff_eq_empty_iff_subset.mp hA (mem_edgeFinset.mpr (show s(x,y) ∈ F.edgeSet from h))
    rw [mem_cutEdges_mk_iff] at hh
    tauto
  let M := H.edgeFinset \ cutEdges H A
  have sub : M ⊆ P.biUnion (fun t ↦ cliquePairs t ∩ M) := by
    intro e he
    have hu : e ∈ used P := by
      by_contra hn
      cases e using Sym2.ind with
      | h x y =>
        obtain ⟨h,hxy⟩ := (mem_monoEdges_mk_iff H A).mp he
        have := hcut (x := x) (y := y) (deleteEdges_adj.mpr ⟨h,hn⟩)
        tauto
    obtain ⟨t,ht,he'⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_inter.mpr ⟨he',he⟩⟩
  refine ⟨A,(Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)⟩
  calc
    _ ≤ ∑ _t ∈ P, 1 := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp (hp.1 _ ht).card_eq
      exact monoOne H A (splitTri H hp hc A hcut hF hab hac hbc ht)
    _ = _ := by simp

theorem dense_leaf_mono_le_packing {P : Finset (Finset V)} (hp : H.IsTrianglePacking P)
    (hc : P.card = trianglePackingNumber H)
    (hm : (Fintype.card V - 1)^2 + 8 ≤ 4 * (H.edgeFinset.card - 3 * P.card)) :
    ∃ A, (H.edgeFinset \ cutEdges H A).card ≤ P.card :=
  dense_leaf_floor H hp hc (by omega)

theorem mono_deletion (A : Finset V) :
    H.CanBeMadeTriangleFree (H.edgeFinset \ cutEdges H A).card := by
  refine ⟨_,fun _ h ↦ mem_edgeFinset.mp (Finset.mem_sdiff.mp h).1, le_rfl, ?_⟩
  intro t ht
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have aux {x y : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V))
      (hne : x ≠ y) : (x ∈ A ↔ y ∉ A) := by
    obtain ⟨h,hn⟩ := deleteEdges_adj.mp (ht.isClique hx hy hne)
    have h' : s(x,y) ∉ H.edgeFinset \ cutEdges H A := hn
    rw [mem_monoEdges_mk_iff] at h'
    tauto
  have ab := aux (by simp) (by simp) hab
  have ac := aux (by simp) (by simp) hac
  have bc := aux (by simp) (by simp) hbc
  tauto

theorem dense_leaf_equalities
    (hm : (Fintype.card V - 1)^2 + 4 < 4 * (H.edgeFinset.card - 3 * trianglePackingNumber H)) :
    (∃ A, (H.edgeFinset \ cutEdges H A).card = trianglePackingNumber H) ∧
    (∀ A, trianglePackingNumber H ≤ (H.edgeFinset \ cutEdges H A).card) ∧
    H.CanBeMadeTriangleFree (trianglePackingNumber H) ∧
    triangleTransversalNumber H = trianglePackingNumber H := by
  obtain ⟨P,hp,hc⟩ := exists_max_trianglePacking H
  obtain ⟨A,hA⟩ := dense_leaf_floor H hp hc (by rwa [hc])
  rw [hc] at hA
  have lower (B : Finset V) := (trianglePackingNumber_le_triangleTransversalNumber H).trans
    (Nat.sInf_le (mono_deletion H B))
  have cov := canBeMadeTriangleFree_mono hA (mono_deletion H A)
  exact ⟨⟨A,hA.antisymm (lower A)⟩,lower,cov,
    (Nat.sInf_le cov).antisymm (trianglePackingNumber_le_triangleTransversalNumber H)⟩

theorem dense_leaf_bound (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hn : 12 * trianglePackingNumber H + 4 ≤ Fintype.card V) :
    (Fintype.card V - 1)^2 + 4 < 4 * (H.edgeFinset.card - 3 * trianglePackingNumber H) := by
  set n := Fintype.card V
  have he : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h : n * (n - 1) = (n - 1)^2 + (n - 1) := by
    nth_rw 1 [show n = n - 1 + 1 by omega]
    ring
  omega

theorem dbtl_of_dense_leaf (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hn : 12 * trianglePackingNumber H + 4 ≤ Fintype.card V) : SatisfiesDBTL H := by
  obtain ⟨P,hp,hc⟩ := exists_max_trianglePacking H
  obtain ⟨A,h⟩ := (dense_leaf_equalities H (dense_leaf_bound H hd hn)).1
  exact ⟨A,P,hp,by omega⟩

theorem dense_leaf_top_four :
    let G := (⊤ : SimpleGraph (Fin 4))
    4 * (G.edgeFinset.card - 3 * trianglePackingNumber G) = (4-1)^2 + 3 ∧
    (∀ A, 2 ≤ (G.edgeFinset \ cutEdges G A).card) ∧
    ∃ A, (G.edgeFinset \ cutEdges G A).card = 2 := by
  dsimp only
  constructor
  · rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, trianglePackingNumber_top_four]
    decide
  constructor
  · intro A
    rw [← triangleTransversalNumber_top_four]
    exact Nat.sInf_le (mono_deletion _ A)
  refine ⟨{0,1}, ?_⟩
  have eq : (⊤ : SimpleGraph (Fin 4)).edgeFinset \ cutEdges ⊤ {0,1} = {s(0,1),s(2,3)} := by
    ext e
    cases e using Sym2.ind with
    | h x y =>
      simp only [mem_monoEdges_mk_iff, top_adj, Finset.mem_insert, Finset.mem_singleton,
        Sym2.eq_iff]
      revert x y
      decide +kernel
  rw [eq, Finset.card_pair (by decide)]

end Erdos167.CardSeven
