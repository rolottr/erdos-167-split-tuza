import Erdos167Split.Reduction
import Erdos167Split.Definitions

/-!
# Split-graph Tuza from the residual cut statement

This file proves, in Lean 4 with Mathlib and only the axioms `propext`, `Classical.choice` and
`Quot.sound`:

1. `SatisfiesResidualCut H`, for a graph `H` on `n` vertices: for every maximum edge-disjoint
   triangle packing `Q` of `H` with `C(n, 2) + 2 * |Q| + 1 ≤ 2 * |E(H)|`, that is
   `2 * (|E(H)| - |Q|) > C(n, 2)`, some cut of `H` leaves at most `2 * |Q|` edges uncut.
2. `split_graph_tuza_of_residual`: let `G` be a finite graph whose vertex set splits into a clique
   `K` and an independent set `Kᶜ`. If every graph `H` on the vertex set `K` satisfies
   `SatisfiesResidualCut`, then for every `k`, if every edge-disjoint triangle packing of `G` has
   at most `k` triangles, `G` can be made triangle-free by deleting at most `2 * k` edges.
3. `split_graph_tuza_of_residual_spec`: the same with the definitions of
   `Erdos167Split/Definitions.lean`; `exists_cut_of_satisfiesResidualCut`: the residual cut
   statement with the packing number `ν_3`; `transversal_le_two_mul_packing_of_residual`:
   `τ_3(G) ≤ 2 * ν_3(G)`.
4. `satisfiesResidualCut_of_induced`: isolated vertices do not matter for the residual cut
   statement. It holds for a graph `H` as soon as it holds for the graph on the vertices of `H`
   that have a neighbour.

Written argument. Let `h` be the maximum size of a *host packing*: a choice, for each `w` in the
independent part, of a matching `f_w` inside `N(w) ∩ K`, the matchings pairwise edge-disjoint. Let
`H` be the graph on `K` of the pairs of `K` that lie in no `f_w`; it has `m = C(|K|, 2) - h` edges.
Let `Q` be a maximum packing of `H`, of size `r`. The `h` triangles `{w} ∪ e`, `e ∈ f_w`, and the
triangles of `Q` form one packing of `G`, so `h + r ≤ ν_3(G)`. This packing need not be maximum.

* If `C(|K|, 2) ≤ 2 (h + r)`, delete all `C(|K|, 2)` edges inside `K`. Every triangle has an edge
  inside `K`.
* Otherwise `2 (m - r) > C(|K|, 2)`, and the residual cut statement gives `A ⊆ K` leaving at most
  `2r` edges of `H` uncut. Delete the `h` edges of the `f_w`, the uncut edges of `H`, and, for each
  `w`, the edges `wu` for `u` in a vertex cover `U_w` of the bipartite graph of the *crossing*
  edges of `H` inside `N(w) ∩ K`. A matching of that bipartite graph could replace `f_w`, so it
  has size at most `|f_w|`, and by König's theorem `|U_w| ≤ |f_w|`. A triangle inside `K` has two
  vertices on one side of `A`. A cross triangle `{w, u, v}` whose base `uv` is neither deleted nor
  uncut has `uv` crossing, so `u ∈ U_w` or `v ∈ U_w`. In total at most `2h + 2r ≤ 2k` edges.

The proof is the proof of `split_graph_tuza_of_dbtl` in `Erdos167Split/Reduction.lean` with the
dense hypothesis replaced by the residual one. The parts that did not change are copied from that
file. What changed: the residual graph `H_rem`, its maximum packing `Q` and the lift of `Q` to `G`
are now taken before the case split, because both cases are measured against `totalSize f + Q.card`
instead of `totalSize f`; the case split tests `K.card.choose 2 ≤ 2 * (totalSize f + Q.card)`; and
the cut of `H_rem` comes from the residual hypothesis. The file was written from the statement in
this repository. No line of any other source is in it.
-/

namespace Erdos167
namespace SplitTuza

open SimpleGraph

/-- Membership in `cutEdges H A` (the lemma of `Erdos167Split/Reduction.lean` is private). -/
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

/-- Membership in `cliquePairs K` (the lemma of `Erdos167Split/Reduction.lean` is private). -/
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

/-- The number of pairs inside `K` (the lemma of `Erdos167Split/Reduction.lean` is private). -/
private theorem card_cliquePairs {V : Type*} [DecidableEq V] (K : Finset V) :
    (cliquePairs K).card = K.card.choose 2 := by
  simpa [cliquePairs] using Sym2.card_image_offDiag K

/-- Residual cut statement for a finite graph `H` on `n = Fintype.card V` vertices: for every
maximum edge-disjoint triangle packing `Q` of `H`, if `2 * (|E(H)| - |Q|) > C(n, 2)`, that is
`C(n, 2) + 2 * |Q| + 1 ≤ 2 * |E(H)|`, then some cut of `H` leaves at most `2 * |Q|` edges uncut. -/
def SatisfiesResidualCut {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ Q : Finset (Finset V), IsTrianglePacking H Q → (∀ Q', IsTrianglePacking H Q' → Q'.card ≤ Q.card) →
    (Fintype.card V).choose 2 + 2 * Q.card + 1 ≤ 2 * H.edgeFinset.card →
      ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ 2 * Q.card

/-- Every finite graph has an edge-disjoint triangle packing of maximum size. -/
private theorem exists_max_packing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ Q : Finset (Finset V), IsTrianglePacking G Q ∧
      ∀ Q', IsTrianglePacking G Q' → Q'.card ≤ Q.card := by
  classical
  have hempty : IsTrianglePacking G (∅ : Finset (Finset V)) := by
    refine ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
    simp [Set.Pairwise]
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun Q : Finset (Finset V) ↦ IsTrianglePacking G Q)) Finset.card
    ⟨∅, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hempty⟩
  exact ⟨Q, (Finset.mem_filter.mp hQ).2, fun Q' hQ' ↦ hmax Q' (by simpa using hQ')⟩

/-- Reduction (maximum host packing, residual graph, its maximum packing, then König). Let `G` be
a finite split graph with clique `K` and independent set `Kᶜ`. If every simple graph `H` on `↥K`
satisfies the residual cut statement `SatisfiesResidualCut H`, then `G` satisfies Tuza's
inequality: a packing bound `k` gives a triangle-free deletion of at most `2 * k` edges. -/
theorem split_graph_tuza_of_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V)
    (hK_clique : G.IsClique (K : Set V))
    (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (hres : ∀ (H : SimpleGraph ↥K) [DecidableRel H.Adj], SatisfiesResidualCut H) :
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
  -- The residual graph `H_rem` on `K`: the pairs of `K` that are no base of `f`.  It has
  -- `C(|K|,2) - totalSize f` edges.  A maximum packing `Q` of `H_rem` and its lift `P_in` to `G`;
  -- `P_out ∪ P_in` is a packing of `G` of size `totalSize f + Q.card` (steps 1 and 2 of the
  -- written argument).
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
  obtain ⟨Q, hQ_pack, hQ_max⟩ := exists_max_packing H_rem
  -- Lift Q to a triangle packing P_in of G disjoint from P_out!
  let P_in : Finset (Finset V) := Q.image (fun t ↦ t.image Subtype.val)
  have hP_in_card : P_in.card = Q.card := by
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
        have hcl := hQ_pack.1 tK htK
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
            (hQ_pack.1 tK htK).isClique ha't hb't (fun h ↦ hab (congrArg Subtype.val h))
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
            (hQ_pack.1 tK htK).isClique ha't hb't (fun h ↦ hab (congrArg Subtype.val h))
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
        exact hQ_pack.2 ht1 ht2 ht12
  have hpack_le_k : totalSize f + Q.card ≤ k := by
    have h := hk (P_out ∪ P_in) hP_tot_pack
    rw [Finset.card_union_of_disjoint hP_disj, hP_out_card, hP_in_card] at h
    exact h
  by_cases hsat : K.card.choose 2 ≤ 2 * (totalSize f + Q.card)
  · -- Case 1 (q ≤ 2(h + r)): all clique edges meet every triangle; there are at most 2 * k of them.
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
  · -- Case 2 (q > 2(h + r)): the residual hypothesis applies to `H_rem` with `Q`.
    have hdense : (Fintype.card ↥K).choose 2 + 2 * Q.card + 1 ≤ 2 * H_rem.edgeFinset.card := by
      rw [Fintype.card_coe]; omega
    obtain ⟨A_K, hDBTL_bound⟩ := hres H_rem Q hQ_pack hQ_max hdense
    -- Build the transversal S = M_used ∪ S_rem ∪ ⋃_{w ∈ I} S_w via König + local-swap optimality!
    let A : Finset V := A_K.image Subtype.val
    let S_rem : Finset (Sym2 V) := (H_rem.edgeFinset \ cutEdges H_rem A_K).image (Sym2.map Subtype.val)
    have hS_rem_card : S_rem.card ≤ 2 * Q.card :=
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

/-- `split_graph_tuza_of_residual` with the specification's `IsTrianglePacking` and
`CanBeMadeTriangleFree`. -/
theorem split_graph_tuza_of_residual_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (hK_clique : G.IsClique (K : Set V))
    (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (hres : ∀ (H : SimpleGraph ↥K) [DecidableRel H.Adj], SatisfiesResidualCut H)
    (k : ℕ) (hk : ∀ T, _root_.SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    _root_.SimpleGraph.CanBeMadeTriangleFree G (2 * k) :=
  split_graph_tuza_of_residual G K hK_clique hI_indep hres k hk

/-- The dense hypothesis of `split_graph_tuza_of_dbtl` implies the residual one. A graph with
`C(n,2) + 2 * |Q| + 1 ≤ 2 * |E(H)|` for a packing `Q` is dense, DBTL gives a cut with at most
`2 * |P|` uncut edges for some packing `P`, and `|P| ≤ |Q|` when `Q` is maximum. -/
theorem satisfiesResidualCut_of_dbtl {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hDBTL : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (Fintype.card V).choose 2 < 2 * H.edgeFinset.card → SatisfiesDBTL H) :
    SatisfiesResidualCut H := by
  intro Q hQ_pack hQ_max hdense
  obtain ⟨A, P, hP_pack, hP_bound⟩ := hDBTL H (by omega)
  exact ⟨A, hP_bound.trans (Nat.mul_le_mul_left 2 (hQ_max P hP_pack))⟩

/-- Consistency check: through the bridge, the residual reduction recovers
`split_graph_tuza_of_dbtl`. -/
theorem split_graph_tuza_of_dbtl_of_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (hK_clique : G.IsClique (K : Set V)) (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (hDBTL : ∀ (H : SimpleGraph ↥K) [DecidableRel H.Adj],
      K.card.choose 2 < 2 * H.edgeFinset.card → SatisfiesDBTL H) :
    ∀ k : ℕ, (∀ T, IsTrianglePacking G T → T.card ≤ k) → CanBeMadeTriangleFree G (2 * k) :=
  split_graph_tuza_of_residual G K hK_clique hI_indep
    (fun H _ ↦ satisfiesResidualCut_of_dbtl H
      (fun H _ h ↦ hDBTL H (by rwa [Fintype.card_coe] at h)))

/-- The residual cut statement with the packing number: if `2 * (|E(H)| - ν_3(H)) > C(n, 2)`,
some cut of `H` leaves at most `2 * ν_3(H)` edges uncut. -/
theorem exists_cut_of_satisfiesResidualCut {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (h : SatisfiesResidualCut H)
    (hdense : (Fintype.card V).choose 2 + 2 * trianglePackingNumber H + 1 ≤ 2 * H.edgeFinset.card) :
    ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ 2 * trianglePackingNumber H := by
  obtain ⟨Q, hQ_pack, hQ_max⟩ := exists_max_packing H
  obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking H
  have hnu : Q.card = trianglePackingNumber H :=
    le_antisymm (card_le_trianglePackingNumber hQ_pack) (hTcard ▸ hQ_max T hT)
  obtain ⟨A, hA⟩ := h Q hQ_pack hQ_max (by rw [hnu]; exact hdense)
  exact ⟨A, by rw [← hnu]; exact hA⟩

/-- Converse of the previous theorem: the residual cut statement is equivalent to its form with
the packing number. -/
theorem satisfiesResidualCut_of_exists_cut {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h : (Fintype.card V).choose 2 + 2 * trianglePackingNumber H + 1 ≤ 2 * H.edgeFinset.card →
      ∃ A : Finset V, (H.edgeFinset \ cutEdges H A).card ≤ 2 * trianglePackingNumber H) :
    SatisfiesResidualCut H := by
  intro Q hQ_pack hQ_max hdense
  obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking H
  have hnu : Q.card = trianglePackingNumber H :=
    le_antisymm (card_le_trianglePackingNumber hQ_pack) (hTcard ▸ hQ_max T hT)
  obtain ⟨A, hA⟩ := h (by rw [← hnu]; exact hdense)
  exact ⟨A, by rw [hnu]; exact hA⟩

/-- Tuza's inequality `τ_3(G) ≤ 2 * ν_3(G)` for every finite split graph whose clique part `K`
carries the residual cut statement for every graph on its vertex set. -/
theorem transversal_le_two_mul_packing_of_residual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (hK_clique : G.IsClique (K : Set V))
    (hI_indep : G.IsIndepSet (K : Set V)ᶜ)
    (hres : ∀ (H : SimpleGraph ↥K) [DecidableRel H.Adj], SatisfiesResidualCut H) :
    triangleTransversalNumber G ≤ 2 * trianglePackingNumber G :=
  Nat.sInf_le (split_graph_tuza_of_residual G K hK_clique hI_indep hres _
    (fun _ hT ↦ card_le_trianglePackingNumber hT))


/-- A Lean-checked instance of the hypothesis of `split_graph_tuza_of_residual`: by
`dbtl_of_card_le_six` and the bridge, every graph on at most 6 vertices satisfies the residual
cut statement. -/
theorem satisfiesResidualCut_of_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : Fintype.card V ≤ 6) :
    SatisfiesResidualCut H :=
  satisfiesResidualCut_of_dbtl H (fun H _ hdense ↦ dbtl_of_card_le_six H hcard hdense)

/-- Tuza's inequality `τ_3(G) ≤ 2 * ν_3(G)` for every finite split graph with a clique part of at
most 6 vertices, obtained through the residual reduction. -/
theorem transversal_le_two_mul_packing_of_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) (hK_card : K.card ≤ 6)
    (hK_clique : G.IsClique (K : Set V)) (hI_indep : G.IsIndepSet (K : Set V)ᶜ) :
    triangleTransversalNumber G ≤ 2 * trianglePackingNumber G :=
  transversal_le_two_mul_packing_of_residual G K hK_clique hI_indep
    (fun H _ ↦ satisfiesResidualCut_of_card_le_six H (by rw [Fintype.card_coe]; exact hK_card))


/-- Isolated vertices do not matter for the residual cut statement: if, for the set `W` of the
vertices of `H` that have a neighbour, the graph `H'` induced on `W` satisfies it, then so does
`H`.  (The instance of `DecidableRel H'.Adj` in the statement is arbitrary: `cutEdges` and
`edgeFinset` do not depend on it.) -/
theorem satisfiesResidualCut_of_induced {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h : ∀ W : Finset V, (∀ v ∈ W, ∃ w, H.Adj v w) →
      ∀ H' : SimpleGraph ↥W, [DecidableRel H'.Adj] → (∀ u v : ↥W, H'.Adj u v ↔ H.Adj u.1 v.1) →
        SatisfiesResidualCut H') : SatisfiesResidualCut H := by
  classical
  intro Q hQ hQmax hdense
  set W : Finset V := Finset.univ.filter (fun v => ∃ w, H.Adj v w) with hWdef
  have hW : ∀ v ∈ W, ∃ w, H.Adj v w := fun v hv => (Finset.mem_filter.mp hv).2
  have hWadj : ∀ {u v : V}, H.Adj u v → u ∈ W := by
    intro u v ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, ha⟩
  let H' : SimpleGraph ↥W :=
    { Adj := fun u v => H.Adj u.1 v.1
      symm := ⟨fun (u v : ↥W) (ha : H.Adj u.1 v.1) => ha.symm⟩
      loopless := ⟨fun u ha => H.loopless.irrefl u ha⟩ }
  have hedges : H'.edgeFinset.image (Sym2.map (Subtype.val : ↥W → V)) = H.edgeFinset := by
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e', he', rfl⟩
      cases e' using Sym2.ind with
      | _ u v => exact he'
    · intro he
      cases e using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := (SimpleGraph.mem_edgeSet H).mp he
        exact ⟨s(⟨u, hWadj hadj⟩, ⟨v, hWadj hadj.symm⟩), (SimpleGraph.mem_edgeSet H').mpr hadj, rfl⟩
  have hinj : Function.Injective (Sym2.map (Subtype.val : ↥W → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hcard : H'.edgeFinset.card = H.edgeFinset.card := by
    rw [← hedges, Finset.card_image_of_injective _ hinj]
  -- every triangle of `H` lies inside `W`
  have htri : ∀ T : Finset V, H.IsNClique 3 T → ∀ x ∈ T, x ∈ W := by
    intro T hT x hx
    have hnt : T.Nontrivial := (Finset.one_lt_card_iff_nontrivial).mp (by rw [hT.card_eq]; decide)
    obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
    exact hWadj (hT.isClique hy hx hyx).symm
  -- a triangle `T` of `H` becomes the triangle `down T hT` of `H'`
  let down : (T : Finset V) → H.IsNClique 3 T → Finset ↥W := fun T hT =>
    T.attach.image (fun x => (⟨x.1, htri T hT x.1 x.2⟩ : ↥W))
  have hdown_val : ∀ (T : Finset V) (hT : H.IsNClique 3 T), (down T hT).image Subtype.val = T := by
    intro T hT
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
      have hba' : b.1 = a.1 := congrArg Subtype.val hba
      have hb' : b.1 ∈ T := b.2
      rw [hba'] at hb'
      exact hb'
    · intro hx
      refine Finset.mem_image.mpr ⟨⟨x, htri T hT x hx⟩, ?_, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach T _, rfl⟩
  have hdown_card : ∀ (T : Finset V) (hT : H.IsNClique 3 T), (down T hT).card = 3 := by
    intro T hT
    have h1 : (down T hT) = T.attach.image (fun x => (⟨x.1, htri T hT x.1 x.2⟩ : ↥W)) := rfl
    rw [h1, Finset.card_image_of_injective]
    · rw [Finset.card_attach, hT.card_eq]
    · intro a b hab
      have h1 : a.1 = b.1 := congrArg (fun z : ↥W => (z : V)) hab
      exact Subtype.ext h1
  have hdown_clique : ∀ (T : Finset V) (hT : H.IsNClique 3 T), H'.IsNClique 3 (down T hT) := by
    intro T hT
    refine ⟨fun x hx y hy hxy => ?_, hdown_card T hT⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a.1 ≠ b.1 := by
      intro heq
      exact hxy (congrArg (fun z : ↥T => (⟨z.1, htri T hT z.1 z.2⟩ : ↥W)) (Subtype.ext heq))
    exact hT.isClique a.2 b.2 hab
  -- the packing `Q` of `H` gives a packing `Q'` of `H'` of the same size
  let Q' : Finset (Finset ↥W) := Q.attach.image (fun p => down p.1 (hQ.1 p.1 p.2))
  have hQ'card : Q'.card = Q.card := by
    have h1 : Q' = Q.attach.image (fun p : ↥Q => down p.1 (hQ.1 p.1 p.2)) := rfl
    rw [h1, Finset.card_image_of_injective]
    · rw [Finset.card_attach]
    · intro a b hab
      have hval : a.1 = b.1 := by
        have h2 := congrArg (Finset.image Subtype.val) hab
        rw [hdown_val _ (hQ.1 a.1 a.2), hdown_val _ (hQ.1 b.1 b.2)] at h2
        exact h2
      exact Subtype.ext hval
  have hQ'pack : IsTrianglePacking H' Q' := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [Q', Finset.mem_image] at ht
      obtain ⟨p, hp, rfl⟩ := ht
      exact hdown_clique p.1 (hQ.1 p.1 p.2)
    · intro t ht u hu htu
      simp only [Q', Finset.mem_coe, Finset.mem_image] at ht hu
      obtain ⟨p, hp, rfl⟩ := ht
      obtain ⟨r, hr, rfl⟩ := hu
      have hne : p.1 ≠ r.1 := by
        intro heq
        exact htu (congrArg (fun z : ↥Q => down z.1 (hQ.1 z.1 z.2)) (Subtype.ext heq))
      have h1 : (down p.1 (hQ.1 p.1 p.2) ∩ down r.1 (hQ.1 r.1 r.2)).image Subtype.val =
          (p.1 : Finset V) ∩ r.1 := by
        rw [Finset.image_inter _ _ Subtype.val_injective, hdown_val _ (hQ.1 p.1 p.2),
          hdown_val _ (hQ.1 r.1 r.2)]
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, h1]
      exact hQ.2 (Finset.mem_coe.mpr p.2) (Finset.mem_coe.mpr r.2) hne
  -- a packing of `H'` lifts to a packing of `H` of the same size
  have hup : ∀ Q'' : Finset (Finset ↥W), IsTrianglePacking H' Q'' →
      IsTrianglePacking H (Q''.image (fun t => t.image Subtype.val)) ∧
        (Q''.image (fun t => t.image Subtype.val)).card = Q''.card := by
    intro Q'' hpack
    have hinj : Function.Injective (fun t : Finset ↥W => t.image Subtype.val) := by
      intro t₁ t₂ h
      ext x
      have h2 : t₁.image Subtype.val = t₂.image Subtype.val := h
      have h3 := congrArg (fun s : Finset V => (x : V) ∈ s) h2
      simp only [Finset.mem_image] at h3
      constructor
      · intro hx
        obtain ⟨a, ha, hax⟩ := h3.mp
          (⟨x, hx, rfl⟩ : ∃ a : ↥W, a ∈ t₁ ∧ (a : V) = (x : V))
        rw [← Subtype.ext hax]
        exact ha
      · intro hx
        obtain ⟨a, ha, hax⟩ := h3.mpr
          (⟨x, hx, rfl⟩ : ∃ a : ↥W, a ∈ t₂ ∧ (a : V) = (x : V))
        rw [← Subtype.ext hax]
        exact ha
    refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injective _ hinj⟩
    · intro t ht
      simp only [Finset.mem_image] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      refine ⟨fun a ha b hb hab => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact ((hpack.1 t ht).isClique hx hy (by intro heq; exact hab (congrArg Subtype.val heq)))
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, (hpack.1 t ht).card_eq]
    · intro t ht u hu htu
      simp only [Finset.mem_coe, Finset.mem_image] at ht hu
      obtain ⟨t, ht, rfl⟩ := ht
      obtain ⟨u, hu, rfl⟩ := hu
      have hne : t ≠ u := by
        intro heq
        exact htu (congrArg (fun z : Finset ↥W => z.image Subtype.val) heq)
      have h1 : (t.image Subtype.val ∩ u.image Subtype.val) = (t ∩ u).image Subtype.val :=
        (Finset.image_inter t u Subtype.val_injective).symm
      rw [h1, Finset.card_image_of_injective _ Subtype.val_injective]
      exact hpack.2 (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr hu) hne
  have hQ'max : ∀ Q'', IsTrianglePacking H' Q'' → Q''.card ≤ Q'.card := by
    intro Q'' hpack
    obtain ⟨hpackH, hcardH⟩ := hup Q'' hpack
    rw [← hcardH, hQ'card]
    exact hQmax _ hpackH
  -- the hypothesis for `H'`
  have hdense' : (Fintype.card ↥W).choose 2 + 2 * Q'.card + 1 ≤ 2 * H'.edgeFinset.card := by
    rw [Fintype.card_coe, hcard, hQ'card]
    have hmono : W.card.choose 2 ≤ (Fintype.card V).choose 2 :=
      Nat.choose_le_choose 2 (Finset.card_le_univ W)
    omega
  obtain ⟨A', hA'⟩ := h W hW H' (fun _ _ => Iff.rfl) Q' hQ'pack hQ'max hdense'
  refine ⟨A'.image Subtype.val, ?_⟩
  have hmem : ∀ x : ↥W, ((x : V) ∈ A'.image Subtype.val ↔ x ∈ A') := fun x =>
    ⟨fun hx => by
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
      exact (Subtype.ext hxy) ▸ hy,
    fun hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have huncut : (H'.edgeFinset \ cutEdges H' A').image (Sym2.map (Subtype.val : ↥W → V)) =
      H.edgeFinset \ cutEdges H (A'.image Subtype.val) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨e', he', rfl⟩
      cases e' using Sym2.ind with
      | _ u v =>
        have hadjH' : H'.Adj u v :=
          (SimpleGraph.mem_edgeSet H').mp (SimpleGraph.mem_edgeFinset.mp he'.1)
        have hadjH : H.Adj (u : V) (v : V) := hadjH'
        refine ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet H).mpr hadjH),
          fun hcut => ?_⟩
        obtain ⟨_, hcross⟩ := (mem_cutEdges_mk_iff H _).mp hcut
        apply he'.2
        refine (mem_cutEdges_mk_iff H' A').mpr ⟨hadjH', ?_⟩
        rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨(hmem u).mp hu, fun hc => hv ((hmem v).mpr hc)⟩
        · exact Or.inr ⟨fun hc => hu ((hmem u).mpr hc), (hmem v).mp hv⟩
    · rintro ⟨he, hnot⟩
      cases e using Sym2.ind with
      | _ u v =>
        have hadj : H.Adj u v := (SimpleGraph.mem_edgeSet H).mp (SimpleGraph.mem_edgeFinset.mp he)
        have hu : u ∈ W := hWadj hadj
        have hv : v ∈ W := hWadj hadj.symm
        have hadj' : H'.Adj (⟨u, hu⟩ : ↥W) (⟨v, hv⟩ : ↥W) := hadj
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩),
          ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet H').mpr hadj'), fun hcut => ?_⟩, rfl⟩
        obtain ⟨_, hcross⟩ := (mem_cutEdges_mk_iff H' A').mp hcut
        apply hnot
        refine (mem_cutEdges_mk_iff H _).mpr
          ⟨(SimpleGraph.mem_edgeSet H).mp (SimpleGraph.mem_edgeFinset.mp he), ?_⟩
        rcases hcross with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨(hmem ⟨u, hu⟩).mpr hx, fun hc => hy ((hmem ⟨v, hv⟩).mp hc)⟩
        · exact Or.inr ⟨fun hc => hx ((hmem ⟨u, hu⟩).mp hc), (hmem ⟨v, hv⟩).mpr hy⟩
  have hfinal : ((H'.edgeFinset \ cutEdges H' A').image (Sym2.map (Subtype.val : ↥W → V))).card ≤
      2 * Q.card := by
    calc _ ≤ (H'.edgeFinset \ cutEdges H' A').card := Finset.card_image_le
      _ ≤ 2 * Q'.card := hA'
      _ = 2 * Q.card := by rw [hQ'card]
  rw [← huncut]
  exact hfinal

end SplitTuza
end Erdos167
