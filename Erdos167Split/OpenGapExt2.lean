import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep
import Erdos167Split.OpenGap
import Erdos167Split.OpenGapExt

/-!
# Six further sufficient conditions for dense graphs

This module continues `Erdos167Split/OpenGapExt.lean` in the same namespace `Erdos167.OpenGap`.
Write b for the fewest edges whose deletion makes a strictly dense graph bipartite
(`2m > C(n, 2)`, with n vertices and m edges). The new criteria are:

* `400b ≤ n²` at every order (constant 400 instead of 3600);
* `2b ≤ n` for `n ≥ 19` (onset 19 instead of 75), and for `n ≥ 11` outside six small
  edge floors (`dbtl_of_n_ge_two_tau_bip_margin`);
* `b ≤ 6` with an edge margin, and without margin for `n ≥ 13`;
* `b ≤ 4` at `n = 11`.

They are constant and threshold sharpenings of the criteria of `OpenGap.lean` and
`OpenGapExt.lean`, obtained in the same two-stage greedy framework. They are not a new
method. `dbtl_of_card_eq_eleven_tau_bip_le` is a corollary of `dbtl_of_global_phase`, and
`dbtl_of_n_ge_two_tau_bip_ge_19` and `dbtl_of_card_ge_thirteen_tau_bip_le_six` are special
cases of the two margin theorems. The proofs use no external computation. Together with the
earlier criteria they settle no whole order `n ≥ 12`. The `split_graph_tuza_of_*` theorems
are conditional reductions: the dense auxiliary graphs that fail the criterion must be
supplied as satisfying DBTL.
-/

open SimpleGraph Finset
namespace Erdos167.OpenGap
open DBTLPrep (cutEdges SatisfiesDBTL)
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/- Local copies of the private cut, stability and matching lemmas of `OpenGapExt.lean`. -/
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

omit [Fintype V] in
private lemma ends (u v : V) : s(u,v).toFinset = {u,v} := by
  ext; simp [Sym2.mem_iff]

private lemma ins (A : Finset V) (u v : V) :
    s(u,v) ∈ inside H A ↔ H.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  simp [inside, ends, insert_subset_iff]

private lemma part (A : Finset V) :
    (inside H A).card + (inside H Aᶜ).card = (monoEdges H A).card := by
  have eq : monoEdges H A = inside H A ∪ inside H Aᶜ := by
    ext e
    induction e using Sym2.ind with
    | h u v => simp only [monoEdges, mem_monoEdges_mk_iff, mem_union, ins, mem_compl]; tauto
  rw [eq, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro e
  induction e using Sym2.ind with
  | h u v => simp only [ins, mem_compl]; tauto

private lemma cost (A : Finset V) :
    (monoEdges H A).card + (cutEdges H A).card = H.edgeFinset.card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

private lemma flip (A : Finset V) : (monoEdges H Aᶜ).card = (monoEdges H A).card := by
  rw [← part, ← part H A, compl_compl, add_comm]

private lemma cross (A : Finset V) :
    (∑ v ∈ Aᶜ, (miss H A v).card) + (cutEdges H A).card = A.card * Aᶜ.card := by
  have hc : (cutEdges H A).card = ∑ v ∈ Aᶜ, (nbr H A v).card := by
    let B := fun v => (nbr H A v).image (fun u => s(v,u))
    have eq : cutEdges H A = Aᶜ.biUnion B := by
      ext e
      induction e using Sym2.ind with
      | h u v =>
        rw [mem_cutEdges_mk_iff, mem_biUnion]
        simp only [B, nbr, mem_image, mem_filter, mem_compl]
        constructor
        · rintro ⟨h, ⟨a,b⟩|⟨a,b⟩⟩
          · exact ⟨v,b,u,⟨a,h.symm⟩,Sym2.eq_swap⟩
          · exact ⟨u,a,v,⟨b,h⟩,rfl⟩
        · rintro ⟨w, hw, t, ⟨ht,h⟩, he⟩
          rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨h,.inr ⟨hw,ht⟩⟩
          · exact ⟨h.symm,.inl ⟨ht,hw⟩⟩
    rw [eq, card_biUnion]
    · refine sum_congr rfl fun v _ => card_image_of_injective _ ?_
      intro a b h
      simp at h; grind
    · intro a ha b _ hn
      change Disjoint (B a) (B b)
      rw [Finset.disjoint_left]
      intro e he hf
      obtain ⟨u,_,rfl⟩ := mem_image.mp he
      obtain ⟨v,hv,h⟩ := mem_image.mp hf
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hn rfl
      · exact mem_compl.mp ha (mem_filter.mp hv).1
  rw [hc, ← sum_add_distrib, mul_comm]
  calc
    _ = ∑ _v ∈ Aᶜ, A.card := sum_congr rfl fun v _ =>
      (add_comm _ _).trans (card_filter_add_card_filter_not (s := A) (H.Adj v))
    _ = _ := by simp

private lemma move (A : Finset V) (v : V) (hv : v ∈ A) :
    (inside H (A.erase v)).card + (nbr H A v).card = (inside H A).card := by
  let B := (nbr H A v).image (fun u => s(v,u))
  have eq : inside H A = inside H (A.erase v) ∪ B := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [ins, mem_union, mem_erase, B, mem_image, nbr, mem_filter]
      constructor
      · rintro ⟨h,ha,hb⟩
        by_cases av : a = v
        · subst a; exact .inr ⟨b,⟨hb,h⟩,rfl⟩
        by_cases bv : b = v
        · subst b; exact .inr ⟨a,⟨ha,h.symm⟩,Sym2.eq_swap⟩
        exact .inl ⟨h,⟨av,ha⟩,bv,hb⟩
      · rintro (⟨h,⟨_,ha⟩,_,hb⟩|⟨u,⟨hu,h⟩,he⟩)
        · exact ⟨h,ha,hb⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨h,hv,hu⟩
        · exact ⟨h.symm,hu,hv⟩
  rw [eq, card_union_of_disjoint]
  · unfold B
    rw [card_image_of_injective _ (show Function.Injective (fun u => s(v,u)) by
      intro a b h; simp at h; grind)]
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨u,_,rfl⟩ := mem_image.mp hf
  exact (mem_erase.mp ((ins H _ _ _).mp he).2.1).1 rfl

private lemma stable (A : Finset V) (h : Minimum H A) : Stable H A := by
  intro v hv
  have a := move H A v hv
  have b := move H (A.erase v)ᶜ v (by simp)
  have e : (A.erase v)ᶜ.erase v = Aᶜ := by
    ext u; simp; grind
  have f : nbr H (A.erase v)ᶜ v = nbr H Aᶜ v := by
    ext u; simp [nbr]; grind
  rw [e,f] at b
  have c := h (A.erase v)
  rw [← part, ← part] at c
  omega

private lemma hit (A : Finset V) {e : Sym2 V} (he : e ∈ inside H A)
    {v : V} (hv : v ∈ Aᶜ) (h : v ∉ choices H Aᶜ e) :
    ∃ u ∈ miss H A v, u ∈ e.toFinset := by
  have hn : ¬ ∀ u ∈ e.toFinset, H.Adj v u := fun p => h (mem_filter.mpr ⟨hv,p⟩)
  push Not at hn
  obtain ⟨u,hu,ha⟩ := hn
  exact ⟨u,mem_filter.mpr ⟨(mem_filter.mp he).2 hu,ha⟩,hu⟩

private lemma twice (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  rw [Nat.choose_two_right]
  have h : n * (n-1) + n = n^2 := by cases n <;> simp; ring
  have p := Nat.mod_add_div n 2
  have q : n % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · have : n*(n-1) = 2*(2*(n/2)^2-n/2) := by
      have := Nat.le_mul_self (n/2)
      have : n*(n-1) + 2*(n/2) = 4*(n/2)^2 := by nlinarith
      omega
    omega
  · have : n*(n-1) = 2*(2*(n/2)^2+n/2) := by nlinarith
    omega

private lemma lower_sum {α : Type*} (S : Finset α) (g : α → ℕ) (k : ℕ)
    (h : ∀ i ∈ S, k ≤ g i) : S.card*k ≤ ∑ i ∈ S, g i := by
  simpa using (sum_le_sum h : (∑ _i ∈ S, k) ≤ ∑ i ∈ S, g i)

private lemma minimum : ∃ A, Minimum H A := by
  obtain ⟨A,_,h⟩ := exists_min_image univ (fun B => (monoEdges H B).card) univ_nonempty
  exact ⟨A,fun B => h B (mem_univ _)⟩

private def g (A : Finset V) (v : V) := (miss H A v).card

private def r (A : Finset V) := ∑ v ∈ Aᶜ, g H A v

private lemma total (A : Finset V) :
    r H A + H.edgeFinset.card = A.card*Aᶜ.card + (monoEdges H A).card := by
  have := cost H A
  have := cross H A
  unfold r g
  omega

private lemma swapR (A : Finset V) : r H Aᶜ = r H A := by
  have := total H A
  have e := total H Aᶜ
  rw [flip,compl_compl,mul_comm] at e
  omega

omit [Fintype V] [DecidableEq V] in
private lemma row (A : Finset V) (v : V) : g H A v + (nbr H A v).card = A.card :=
  (add_comm _ _).trans (card_filter_add_card_filter_not (s := A) (H.Adj v))

private def Slack (A : Finset V) (d : V → ℕ) :=
  ∀ v ∈ A, (nbr H A v).card + g H Aᶜ v ≤ Aᶜ.card + d v

private lemma slack0 (A : Finset V) (h : Minimum H A) : Slack H A 0 := by
  intro v hv
  have := stable H A h v hv
  have := row H Aᶜ v
  omega

/- Remove one triangle with base e in A and apex z outside A. -/
private structure Step (A : Finset V) (e : Sym2 V) (z : V)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  le : G ≤ H
  pack : trianglePackingNumber G + 1 ≤ trianglePackingNumber H
  erase : inside G A = (inside H A).erase e
  other : inside G Aᶜ = inside H Aᶜ
  col : ∀ v ∈ Aᶜ, g G A v = g H A v + if v = z then 2 else 0
  exactMiss : ∀ v ∈ Aᶜ, miss G A v = miss H A v ∪ (if v = z then e.toFinset else ∅)
  balance : ∀ v ∈ A, (nbr G A v).card + g G Aᶜ v ≤ (nbr H A v).card + g H Aᶜ v
  keep : ∀ i, ∀ w ∈ choices H Aᶜ i, i ∈ inside G A → w ≠ z → w ∈ choices G Aᶜ i

private lemma step (A : Finset V) (e : Sym2 V) (he : e ∈ inside H A)
    (z : V) (hz : z ∈ choices H Aᶜ e) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, Step H A e z G := by
  classical
  induction e using Sym2.ind with
  | h a b =>
  obtain ⟨ab,ha,hb⟩ := (ins H A _ _).mp he
  obtain ⟨zc,adj⟩ := mem_filter.mp hz
  rw [ends] at adj
  have za := adj a (by simp)
  have zb := adj b (by simp)
  have zn := mem_compl.mp zc
  have ne := ab.ne
  let T : Finset V := {z,a,b}
  let G := H.deleteEdges {i | i.toFinset ⊆ T}
  have rule (u v : V) : G.Adj u v ↔ H.Adj u v ∧ ¬ (u ∈ T ∧ v ∈ T) := by
    simp [G,deleteEdges_adj,ends,insert_subset_iff]
  have sub : G ≤ H := H.deleteEdges_le _
  refine ⟨G, inferInstance, sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have cl : H.IsNClique 3 T := isNClique_three_triple za zb ab
    obtain ⟨P,p,c⟩ := exists_max_trianglePacking G
    have sep (t) (ht : t ∈ P) : (T ∩ t).card ≤ 1 := by
      rw [card_le_one]
      intro u hu v hv
      by_contra no
      exact ((rule u v).mp ((p.1 t ht).isClique (mem_inter.mp hu).2 (mem_inter.mp hv).2 no)).2
        ⟨(mem_inter.mp hu).1,(mem_inter.mp hv).1⟩
    have n : T ∉ P := by
      intro h
      have := sep T h
      rw [inter_self,cl.card_eq] at this
      omega
    have q := isTrianglePacking_mono_graph sub p
    have ok : H.IsTrianglePacking (insert T P) := by
      refine ⟨fun t ht => (mem_insert.mp ht).elim (fun h => h.symm ▸ cl) (q.1 t),?_⟩
      rw [coe_insert,Set.pairwise_insert]
      exact ⟨q.2,fun t ht _ => ⟨sep _ ht,by rw [inter_comm]; exact sep _ ht⟩⟩
    simpa [n,c] using card_le_trianglePackingNumber ok
  · ext i
    induction i using Sym2.ind with
    | h u v =>
      have := H.loopless.irrefl u
      simp only [ins,mem_erase,rule,T,mem_insert,mem_singleton]
      grind
  · ext i
    induction i using Sym2.ind
    simp only [ins,rule,T,mem_insert,mem_singleton,mem_compl]
    grind
  · intro v hv
    have vn := mem_compl.mp hv
    by_cases h : v = z
    · subst v
      have eq : miss G A z = insert a (insert b (miss H A z)) := by
        ext u
        simp only [miss,mem_filter,rule,T,mem_insert,mem_singleton]
        grind
      simp [g,eq,ne,show a ∉ miss H A z by simp [miss,za],
        show b ∉ miss H A z by simp [miss,zb],Nat.add_assoc]
    have eq : miss G A v = miss H A v := by
      ext u
      simp only [miss,mem_filter,rule,T,mem_insert,mem_singleton]
      grind
    simp [g,eq,h]
  · intro v hv
    have := mem_compl.mp hv
    ext x
    rw [ends]
    split <;> simp only [mem_union,mem_filter,miss,rule,T,mem_insert,mem_singleton,
      notMem_empty] <;> grind
  · intro v hv
    by_cases t : v ∈ T
    · obtain ⟨w,hw,vw,vt⟩ : ∃ w ∈ A, H.Adj v w ∧ ∀ u ∈ T, u ∈ A → u ≠ v → u = w := by
        simp only [T,mem_insert,mem_singleton] at t ⊢
        have := ab.symm
        grind
      have wT : w ∈ T := by
        simp only [T,mem_insert,mem_singleton] at *
        grind
      have h1 : nbr G A v = (nbr H A v).erase w := by
        ext u
        have := H.loopless.irrefl v
        simp only [nbr,mem_filter,mem_erase,rule]
        grind
      have h2 : miss G Aᶜ v ⊆ insert z (miss H Aᶜ v) := by
        intro u
        simp only [miss,mem_filter,rule,T,mem_insert,mem_singleton,mem_compl]
        grind
      have := (card_le_card h2).trans (card_insert_le _ _)
      rw [h1,card_erase_of_mem (show w ∈ nbr H A v from mem_filter.mpr ⟨hw,vw⟩)]
      have := card_pos.mpr (show (nbr H A v).Nonempty from ⟨w,mem_filter.mpr ⟨hw,vw⟩⟩)
      unfold g at *
      omega
    have eq : miss G Aᶜ v = miss H Aᶜ v := by ext; simp [miss,rule,t]
    have eq' : nbr G A v = nbr H A v := by ext; simp [nbr,rule,t]
    simp only [g,eq,eq',le_refl]
  · intro i w hw hi wn
    obtain ⟨wc,wc'⟩ := mem_filter.mp hw
    have nt : w ∉ T := by
      have := mem_compl.mp wc
      simp only [T,mem_insert,mem_singleton]
      grind
    exact mem_filter.mpr ⟨wc,fun u hu => (rule _ _).mpr ⟨wc' u hu,fun h => nt h.1⟩⟩

/- Aggregate invariants after s deletions, always with bases in A. -/
private structure Stage (A : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) : Prop where
  le : G ≤ H
  pack : trianglePackingNumber G + s ≤ trianglePackingNumber H
  count : (inside G A).card + s = (inside H A).card
  other : inside G Aᶜ = inside H Aᶜ
  budget : r G A = r H A + 2*s
  balance : ∀ v ∈ A, (nbr G A v).card + g G Aᶜ v ≤ (nbr H A v).card + g H Aᶜ v

private lemma Stage.preserve {H : SimpleGraph V} [DecidableRel H.Adj] {A : Finset V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (a : Stage H A G s)
    (d : V → ℕ) (h : Slack H A d) : Slack G A d :=
  fun i hi => (a.balance i hi).trans (h i hi)

private lemma start (A : Finset V) : Stage H A H 0 :=
  ⟨le_rfl,le_rfl,rfl,rfl,rfl,fun _ _ => le_rfl⟩

private lemma advance {A : Finset V} {e : Sym2 V} {z : V}
    {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj] {s : ℕ}
    (a : Step H A e z G) (he : e ∈ inside H A) (hz : z ∈ Aᶜ)
    (b : Stage G A J s) : Stage H A J (s+1) := by
  refine ⟨b.le.trans a.le,by have := a.pack; have := b.pack; omega,?_,
    b.other.trans a.other,?_,fun v hv => (b.balance v hv).trans (a.balance v hv)⟩
  · rw [← add_assoc,b.count,a.erase,card_erase_add_one he]
  have eq : r G A = r H A + 2 := by
    unfold r
    rw [sum_congr rfl a.col,sum_add_distrib]
    simp [hz]
  rw [b.budget,eq]
  omega

omit [Fintype V] [DecidableEq V] in
private lemma inc {G : SimpleGraph V} [DecidableRel G.Adj] (h : G ≤ H)
    (A : Finset V) (v : V) : g H A v ≤ g G A v := by
  exact card_le_card fun _ hu => mem_filter.mpr
    ⟨(mem_filter.mp hu).1,fun e => (mem_filter.mp hu).2 (h e)⟩

private lemma debit {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {d : V → ℕ}
    {A : Finset V} (a : Stage H A G s) (h : Slack H Aᶜ 0)
    (c : ∀ v ∈ Aᶜ, g G A v ≤ g H A v + d v) : Slack G Aᶜ d := by
  intro v hv
  have eq : nbr G Aᶜ v = nbr H Aᶜ v := by
    ext w
    have e := Iff.of_eq (congrArg (fun S => s(v,w) ∈ S) a.other)
    simp only [ins,nbr,mem_filter,hv] at e ⊢
    tauto
  have := h v hv
  rw [eq,compl_compl]
  rw [compl_compl,Pi.zero_apply] at this
  have := c v hv
  omega

private def Block (A C : Finset V) : Prop :=
  ∀ e ∈ inside H A, ∀ v ∈ C, v ∉ choices H Aᶜ e

private lemma greedy (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (B : V → ℕ) (init : ∀ v ∈ Aᶜ, g H A v ≤ B v) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∃ s,
      Stage H A G s ∧ (∀ v ∈ Aᶜ, g G A v ≤ B v) ∧
      Block G A (Aᶜ.filter fun v => g G A v + 2 ≤ B v) := by
  classical
  by_cases h : Block H A (Aᶜ.filter fun v => g H A v + 2 ≤ B v)
  · exact ⟨H,_,0,start H A,init,h⟩
  unfold Block at h
  push Not at h
  obtain ⟨e,he,z,hz,ok⟩ := h
  obtain ⟨G,dec,a⟩ := step H A e he z ok
  have c : ∀ v ∈ Aᶜ, g G A v ≤ B v := by
    intro v hv
    rw [a.col v hv]
    split
    · subst v; exact (mem_filter.mp hz).2
    exact init v hv
  obtain ⟨J,d,s,b,t,u⟩ := greedy G A B c
  exact ⟨J,d,s+1,advance H a he (mem_filter.mp hz).1 b,t,u⟩
termination_by (inside H A).card
decreasing_by rw [a.erase]; exact card_erase_lt_of_mem he

private lemma free (A : Finset V) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∃ s,
      Stage H A G s ∧ Block G A Aᶜ := by
  have bd (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : g G A v ≤ A.card :=
    card_le_card (filter_subset _ _)
  obtain ⟨G,d,s,a,_,b⟩ := greedy H A (fun _ => A.card+2)
    (fun v _ => (bd H v).trans (by omega))
  exact ⟨G,d,s,a,fun e he v hv => b e he v (mem_filter.mpr ⟨hv,Nat.add_le_add_right (bd G v) _⟩)⟩

private lemma charge {α : Type*} [DecidableEq α] (f : α → ℕ) {S D : Finset α}
    (sub : D ⊆ S) (l a : ℕ) (base : ∀ v ∈ S, l ≤ f v)
    (high : ∀ v ∈ D, a ≤ f v) :
    S.card*l + D.card*(a-l) ≤ ∑ v ∈ S, f v := by
  have t := lower_sum (S \ D) f l (fun v hv => base v (mem_sdiff.mp hv).1)
  have w := lower_sum D f (l+(a-l)) (fun v hv => by
    have := base v (sub hv)
    have := high v hv
    omega)
  rw [mul_add] at w
  have z := congrArg (· * l) (card_sdiff_add_card_eq_card sub)
  rw [add_mul] at z
  have := sum_sdiff (f := f) sub
  omega

/- A column with l holes covers the remaining requests. Each column seeing a
maximum-degree row must miss all a neighbours of that row. -/
private lemma loss (A C : Finset V) (sub : C ⊆ Aᶜ) (pos : C.Nonempty)
    (d : ℕ) (st : Slack H A (fun _ => d)) (bl : Block H A C) (k : 0 < (inside H A).card) :
    ∃ l a : ℕ, 1 ≤ l ∧ (inside H A).card ≤ l*a ∧
      C.card*l + (a-d-(Aᶜ.card-C.card))*(a-l) ≤ ∑ v ∈ C, g H A v ∧
      (a-d-(Aᶜ.card-C.card))*a ≤ r H A := by
  obtain ⟨e,he⟩ := card_pos.mp k
  obtain ⟨z,hz,lo⟩ := exists_min_image C (g H A) pos
  obtain ⟨u,hu,_⟩ := hit H A he (sub hz) (bl e he z hz)
  obtain ⟨w,hw,hi⟩ := exists_max_image A (fun v => (nbr H A v).card)
    ⟨u,(mem_filter.mp hu).1⟩
  let a := (nbr H A w).card
  let D := nbr H Aᶜ w ∩ C
  have ds : D ⊆ C := inter_subset_right
  have cnt : a-d-(Aᶜ.card-C.card) ≤ D.card := by
    have ss : nbr H Aᶜ w ∪ C ⊆ Aᶜ := union_subset (filter_subset _ _) sub
    have := card_le_card ss
    have := card_union_add_card_inter (nbr H Aᶜ w) C
    have := st w hw
    dsimp only at this
    have := row H Aᶜ w
    unfold a D
    omega
  have high (v) (hv : v ∈ D) : a ≤ g H A v := by
    apply card_le_card
    intro i h
    obtain ⟨ii,wi⟩ := mem_filter.mp h
    have q := (ins H A w i).mpr ⟨wi,hw,ii⟩
    obtain ⟨j,hj,h⟩ := hit H A q (sub (ds hv)) (bl _ q _ (ds hv))
    rw [ends,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ((mem_filter.mp hj).2 (((mem_filter.mp (mem_inter.mp hv).1).2 : H.Adj j v).symm)).elim
    exact hj
  refine ⟨g H A z,a,card_pos.mpr ⟨u,hu⟩,?_,?_,?_⟩
  · let B (v : V) := (nbr H A v).image (fun i => s(v,i))
    have cover : inside H A ⊆ (miss H A z).biUnion B := by
      intro i h
      obtain ⟨v,hv,vi⟩ := hit H A h (sub hz) (bl i h z hz)
      have eq := Sym2.other_spec (Sym2.mem_toFinset.mp vi)
      have hh := (ins H A _ _).mp (eq.symm ▸ h)
      exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨_,mem_filter.mpr ⟨hh.2.2,hh.1⟩,eq⟩⟩
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    simpa [g] using (sum_le_sum (s := miss H A z) (f := fun v => (B v).card)
      (g := fun _ => a) fun v hv => card_image_le.trans (hi v (mem_filter.mp hv).1))
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) _).trans
      (charge _ ds _ _ lo high)
  exact (Nat.mul_le_mul_right _ cnt).trans
    ((lower_sum D _ a high).trans (sum_le_sum_of_subset (ds.trans sub)))

private lemma flipMin (A : Finset V) (h : Minimum H A) : Minimum H Aᶜ :=
  fun B => (flip H A).le.trans (h B)

private lemma fail (A : Finset V) (no : ¬ SatisfiesDBTL H) :
    2*trianglePackingNumber H < (monoEdges H A).card := by
  obtain ⟨P,p,c⟩ := exists_max_trianglePacking H
  exact lt_of_not_ge fun h => no ⟨A,P,p,c.symm ▸ h⟩

private lemma size (A : Finset V) : A.card+Aᶜ.card = Fintype.card V := by
  rw [card_compl]; have := card_le_univ A; omega

private lemma hall {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (E : Finset α) (L : α → Finset β) (d : ℕ)
    (bound : ∀ J ⊆ E, J.card ≤ (J.biUnion L).card + d) :
    ∃ S ⊆ E, ∃ f : α → β, Set.InjOn f S ∧ (∀ e ∈ S, f e ∈ L e) ∧ E.card ≤ S.card + d := by
  classical
  let B (i : ↥E) := (L i).disjSum (range d)
  have cond : ∀ I : Finset ↥E, I.card ≤ (I.biUnion B).card := by
    intro I
    rcases I.eq_empty_or_nonempty with h|⟨a,ha⟩
    · simp [h]
    let J := I.image Subtype.val
    have hJ : J ⊆ E := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    have sub : (J.biUnion L).disjSum (range d) ⊆ I.biUnion B := by
      intro x hx
      rcases mem_disjSum.mp hx with ⟨b,hb,rfl⟩|⟨k,hk,rfl⟩
      · obtain ⟨e,he,h⟩ := mem_biUnion.mp hb
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨i,hi,mem_disjSum.mpr (.inl ⟨b,h,rfl⟩)⟩
      exact mem_biUnion.mpr ⟨a,ha,mem_disjSum.mpr (.inr ⟨k,hk,rfl⟩)⟩
    have c := card_le_card sub
    rw [card_disjSum, card_range] at c
    exact (card_image_of_injective I Subtype.val_injective).symm.le.trans ((bound J hJ).trans c)
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective B).mp cond
  let v := Classical.arbitrary β
  let u (e : α) := if h : e ∈ E then g ⟨e,h⟩ else Sum.inl v
  let f (e : α) := Sum.elim id (fun _ => v) (u e)
  let S := E.filter (fun e => Sum.inl (f e) = u e)
  have inj' : Set.InjOn u E := by
    intro a ha b hb eq
    simp only [u, dite_eq_left (mem_coe.mp ha), dite_eq_left (mem_coe.mp hb)] at eq
    exact congrArg Subtype.val (inj eq)
  refine ⟨S,filter_subset _ _,f,?_,?_,?_⟩
  · intro a ha b hb eq
    obtain ⟨aE,ae⟩ := mem_filter.mp ha
    obtain ⟨bE,be⟩ := mem_filter.mp hb
    exact inj' aE bE (ae.symm.trans ((congrArg Sum.inl eq).trans be))
  · intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    have h := hg ⟨e,a⟩
    change Sum.inl (f e) = u e at b
    rw [show u e = g ⟨e,a⟩ from dite_eq_left a] at b
    rw [← b] at h
    simpa [B] using h
  · have c : (E \ S).card ≤ ((range d).image (Sum.inr : ℕ → β ⊕ ℕ)).card := by
      refine card_le_card_of_injOn u ?_ (inj'.mono (show ↑(E \ S) ⊆ (E : Set α) from
        fun _ h => (mem_sdiff.mp h).1))
      intro e he
      obtain ⟨a,b⟩ := mem_sdiff.mp he
      have h : u e ∈ B ⟨e,a⟩ := by rw [show u e = g ⟨e,a⟩ from dite_eq_left a]; exact hg _
      rcases mem_disjSum.mp h with ⟨w,_,hw⟩|⟨k,hk,eq⟩
      · exact (b (mem_filter.mpr ⟨a,by simp [f, ← hw]⟩)).elim
      exact mem_image.mpr ⟨k,hk,eq⟩
    rw [card_image_of_injective _ Sum.inr_injective, card_range,
      card_sdiff_of_subset (show S ⊆ E from filter_subset _ _)] at c
    omega

private lemma star_size (A : Finset V) {J : Finset (Sym2 V)} (_sub : J ⊆ inside H A)
    {u : V} (hub : ∀ e ∈ J, u ∈ e.toFinset) {B : Finset V}
    (leaf : ∀ v, s(u,v) ∈ J → v ∈ B) : J.card ≤ B.card := by
  refine card_le_card_of_surjOn (fun v => s(u,v)) ?_
  intro e he
  have h := Sym2.other_spec (Sym2.mem_toFinset.mp (hub e he))
  exact ⟨_,leaf _ (h.symm ▸ mem_coe.mp he),h⟩

private lemma assigned (A : Finset V) (S : Finset (Sym2 V)) (f : Sym2 V → V)
    (sub : S ⊆ inside H A) (fi : Set.InjOn f S) (ok : ∀ e ∈ S, f e ∈ choices H Aᶜ e) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      Stage H A G S.card ∧ (∀ i ∈ S, i.toFinset ⊆ miss G A (f i)) ∧ ∀ v ∈ Aᶜ, g G A v = g H A v + if v ∈ S.image f then 2 else 0 := by
  classical
  induction S using Finset.induction_on generalizing H with
  | empty => exact ⟨H,_,by simpa using start H A,by simp,by simp⟩
  | @insert e S ne ih =>
    obtain ⟨G,dec,a⟩ := step H A e (sub (mem_insert_self ..)) _ (ok e (mem_insert_self ..))
    have dif (i) (hi : i ∈ S) : f i ≠ f e :=
      fun h => ne (fi (mem_insert_of_mem hi) (mem_insert_self ..) h ▸ hi)
    have t : S ⊆ inside G A := by
      rw [a.erase]
      exact fun i hi => mem_erase.mpr ⟨by grind,sub (mem_insert_of_mem hi)⟩
    obtain ⟨J,d,b,remain,c⟩ := ih G t (fi.mono (by intro i h; exact mem_insert_of_mem h))
      (fun i hi => a.keep i _ (ok i (mem_insert_of_mem hi)) (t hi) (dif i hi))
    rw [card_insert_of_notMem ne]
    refine ⟨J,d,advance H a (sub (mem_insert_self ..))
      (mem_filter.mp (ok e (mem_insert_self ..))).1 b,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · intro w hw
        have h : w ∈ miss G A (f i) := by
          rw [a.exactMiss _ (mem_filter.mp (ok i (mem_insert_self ..))).1,ite_eq_left rfl]
          exact mem_union_right _ hw
        exact mem_filter.mpr ⟨(mem_filter.mp h).1,fun t => (mem_filter.mp h).2 (b.le t)⟩
      exact remain _ hi
    intro v hv
    have no : f e ∉ S.image f := fun h => by
      obtain ⟨i,hi,h⟩ := mem_image.mp h
      exact dif i hi h
    rw [c v hv,a.col v hv,image_insert]
    simp only [mem_insert]
    split_ifs <;> grind

private lemma maximal {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (E : Finset α) (L : α → Finset β) (d : ℕ)
    (bound : ∀ J ⊆ E, J.card ≤ (J.biUnion L).card + d) :
    ∃ S ⊆ E, ∃ f : α → β, Set.InjOn f S ∧ (∀ e ∈ S, f e ∈ L e) ∧ E.card ≤ S.card + d ∧
      (∀ R ⊆ E, ∀ i, Set.InjOn i (↑R : Set α) → (∀ e ∈ R, i e ∈ L e) → R.card ≤ S.card) ∧
      ∀ e ∈ E, e ∉ S → L e ⊆ S.image f := by
  classical
  let B := E.powerset.filter fun (S : Finset α) => ∃ f : α → β, Set.InjOn f S ∧ ∀ e ∈ S, f e ∈ L e
  obtain ⟨R,hr,g,gi,hg,dr⟩ := hall E L d bound
  have rb : R ∈ B := mem_filter.mpr ⟨mem_powerset.mpr hr,g,gi,hg⟩
  obtain ⟨S,hS,top⟩ := exists_max_image B card ⟨R,rb⟩
  obtain ⟨sub,f,fi,hf⟩ := mem_filter.mp hS
  have se := mem_powerset.mp sub
  refine ⟨S,se,f,fi,hf,by have := top R rb; omega,fun T t i j k => top T (mem_filter.mpr ⟨mem_powerset.mpr t,i,j,k⟩),?_⟩
  intro e he hn v hv
  by_contra no
  have diff : ∀ i ∈ S, f i ≠ v := fun i hi eq => no (mem_image.mpr ⟨i,hi,eq⟩)
  have ok : insert e S ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he se),Function.update f e v,?_,?_⟩
    · intro a ha b hb eq
      simp only [mem_coe, mem_insert] at ha hb
      rcases ha with rfl|ha <;> rcases hb with rfl|hb
      · rfl
      · have ne : b ≠ a := by grind
        simp [ne, (diff b hb).symm] at eq
      · have ne : a ≠ b := by grind
        simp [ne, diff a ha] at eq
      · rw [Function.update_of_ne (show a ≠ e by grind),
          Function.update_of_ne (show b ≠ e by grind)] at eq
        exact fi ha hb eq
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · simpa using hv
      rw [Function.update_of_ne (show a ≠ e by grind)]
      exact hf a ha
  have := top _ ok
  rw [card_insert_of_notMem hn] at this
  omega

private lemma parabola (n m b x y r i : ℕ) (size : x+y=n)
    (cnt : r+m=x*y+b) (dense : n.choose 2 < 2*m) :
    4*r+2*i*n+2 ≤ 4*i*y+4*b+n+i*i := by
  linarith only [sq_nonneg ((x:ℤ)-y-i),cnt,twice n,
    show n.choose 2 + 1 ≤ 2*m from dense,congrArg (· ^2) size,congrArg (· * i) size]

private lemma tangent (a l t : ℕ) : 2*t*a ≤ a*(a-l)+l*a+t*t := by
  nlinarith only [sq_nonneg ((a:ℤ)-t),Nat.mul_le_mul_left a (show a ≤ a-l+l by omega)]

private lemma fullChoice (A : Finset V) {z : V} (hz : z ∈ Aᶜ) (h : g H A z = 0)
    {e : Sym2 V} (he : e ∈ inside H A) : z ∈ choices H Aᶜ e := by
  refine mem_filter.mpr ⟨hz,fun i hi => ?_⟩
  by_contra no
  have t : i ∈ miss H A z := mem_filter.mpr ⟨(mem_filter.mp he).2 hi,no⟩
  exact notMem_empty _ (card_eq_zero.mp h ▸ t)

/- Among maximum cuts minimize the larger internal edge count. -/
private def Best (A : Finset V) := Minimum H A ∧ (inside H Aᶜ).card ≤ (inside H A).card ∧
  ∀ B, Minimum H B → (inside H A).card ≤ max (inside H B).card (inside H Bᶜ).card

private lemma bestCut : ∃ A, Best H A := by
  classical
  obtain ⟨A,h⟩ := minimum H
  obtain ⟨B,hb,lo⟩ := exists_min_image (univ.filter (Minimum H))
    (fun C => max (inside H C).card (inside H Cᶜ).card) ⟨A,by simp [h]⟩
  have b := (mem_filter.mp hb).2
  rcases le_total (inside H B).card (inside H Bᶜ).card with t|t
  · exact ⟨Bᶜ,flipMin H B b,by rwa [compl_compl],fun C hc =>
      (le_max_right ..).trans (lo C (by simp [hc]))⟩
  exact ⟨B,b,t,fun C hc => (le_max_left ..).trans (lo C (by simp [hc]))⟩

private lemma strict (A : Finset V) (h : Best H A) (v : V) (hv : v ∈ A)
    (pos : 0 < (nbr H A v).card)
    (lt : (nbr H A v).card+(inside H Aᶜ).card < (inside H A).card) :
    (nbr H A v).card < (nbr H Aᶜ v).card := by
  by_contra! no
  have a := move H A v hv
  have b := move H (A.erase v)ᶜ v (by simp)
  have e : (A.erase v)ᶜ.erase v = Aᶜ := by ext u; simp; grind
  have f : nbr H (A.erase v)ᶜ v = nbr H Aᶜ v := by ext u; simp [nbr]; grind
  rw [e,f] at b
  have hm : Minimum H (A.erase v) := by
    intro C
    have := h.1 C
    rw [← part] at this ⊢
    omega
  have := h.2.2 _ hm
  omega

private lemma pair (A : Finset V) (J : Finset (Sym2 V)) (js : J ⊆ inside H A) (cnt : 4 ≤ J.card)
    (lo : ∀ v ∈ A, ¬ ∀ i ∈ J, v ∈ i.toFinset) :
    ∃ e ∈ J, ∃ f ∈ J, Disjoint e.toFinset f.toFinset := by
  by_contra! no
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < J.card by omega)
  induction e using Sym2.ind with
  | h u v =>
  have inter {a b c d : V} (ab : s(a,b) ∈ J) (cd : s(c,d) ∈ J) :
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    have := no _ ab _ cd
    simp only [ends,Finset.disjoint_left,mem_insert,mem_singleton] at this
    grind
  have spare (a : V) (ha : a ∈ A) : ∃ c d : V, s(c,d) ∈ J ∧ a ≠ c ∧ a ≠ d := by
    by_contra! bad
    apply lo a ha
    intro i hi
    induction i using Sym2.ind with
    | h c d => simp only [ends,mem_insert,mem_singleton]; grind
  obtain ⟨uv,hu,hv⟩ := (ins H A _ _).mp (js he)
  obtain ⟨a,b,ab,ua,ub⟩ := spare u hu
  obtain ⟨c,d,cd,vc,vd⟩ := spare v hv
  have sub : J ⊆ {s(u,v),s(a,b),s(c,d)} := by
    intro i hi
    induction i using Sym2.ind with
    | h w z =>
    have i0 := inter he ab
    have i1 := inter he cd
    have i2 := inter ab cd
    have i3 := inter hi he
    have i4 := inter hi ab
    have i5 := inter hi cd
    have i6 := ((ins H A _ _).mp (js hi)).1.ne
    have i7 := uv.ne
    clear * - i0 i1 i2 i3 i4 i5 i6 i7 ua ub vc vd
    simp only [mem_insert,mem_singleton,Sym2.eq_iff]
    grind
  have := card_le_card sub
  have := card_insert_le s(u,v) {s(a,b),s(c,d)}
  have := card_insert_le s(a,b) {s(c,d)}
  have := card_singleton s(c,d)
  omega

private lemma manyFull (A U : Finset V) (us : U ⊆ Aᶜ)
    (full : ∀ z ∈ U, g H A z = 0)
    (p : ℕ) (pc : U.card = p) (pos : 2 ≤ p)
    (cnt : 2*p < (inside H A).card) (deg : ∀ v ∈ A, (nbr H A v).card ≤ p+1) :
    p < trianglePackingNumber H := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨S,sub,sc⟩ := exists_subset_card_eq (show p-1 ≤ (inside H A).card by omega)
  have eq : S.card = (U.erase z).card := by rw [card_erase_of_mem hz]; omega
  let i := Finset.equivOfCardEq eq
  let f (e : Sym2 V) := if he : e ∈ S then (i ⟨e,he⟩).val else z
  have mem (e) (he : e ∈ S) : f e ∈ U.erase z := by simp [f,he]
  have fi : Set.InjOn f S := by
    intro a ha b hb h
    simp only [mem_coe] at ha hb
    simp only [f,dite_eq_left ha,dite_eq_left hb] at h
    exact congrArg Subtype.val (i.injective (Subtype.ext h))
  obtain ⟨G,dec,t,_,q⟩ := assigned H A S f sub fi (fun e he =>
    fullChoice H A (us (mem_erase.mp (mem e he)).2)
      (full _ (mem_erase.mp (mem e he)).2) (sub he))
  have zf : g G A z = 0 := by
    have nz : z ∉ S.image f := by
      intro h
      obtain ⟨e,he,eqf⟩ := mem_image.mp h
      exact (mem_erase.mp (mem e he)).1 eqf
    simp [q z (us hz),nz,full z hz]
  have := t.count
  obtain ⟨e,he,j,hj,dj⟩ := pair G A (inside G A) (Subset.refl _) (by omega) (by
    intro v hv hub
    have cnt' : (inside G A).card ≤ (nbr G A v).card := by
      refine star_size G A (Subset.refl _) hub ?_
      intro i hi
      have hh := (ins G A _ _).mp hi
      exact mem_filter.mpr ⟨hh.2.2,hh.1⟩
    have a : nbr G A v ⊆ nbr H A v := fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,t.le (mem_filter.mp h).2⟩
    have := card_le_card a
    have := deg v hv
    omega)
  obtain ⟨J,d,st⟩ := step G A e he z (fullChoice G A (us hz) zf he)
  have ok : z ∈ choices J Aᶜ j := by
    refine mem_filter.mpr ⟨us hz,fun v hv => ?_⟩
    by_contra bad
    have h : v ∈ miss J A z := mem_filter.mpr ⟨(mem_filter.mp hj).2 hv,bad⟩
    rw [st.exactMiss z (us hz),ite_eq_left rfl,card_eq_zero.mp zf,empty_union] at h
    exact disjoint_left.mp dj h hv
  obtain ⟨K,d',t'⟩ := step J A j (by
    rw [st.erase]; exact mem_erase.mpr ⟨by rintro rfl; simp at dj,hj⟩) z ok
  have := t.pack
  have := st.pack
  have := t'.pack
  omega

private def RangeOK (n b p : ℕ) := 11 ≤ n ∧ (2*b ≤ n ∨ n = 11 ∧ b ≤ 6) ∧
  2 ≤ p ∧ 2*p < b ∧ b ≤ 2*p+2

private lemma hallCalc (n b p r y j k u a l d : ℕ) (band : RangeOK n b p)
    (par : ∀ i : ℕ, 4*r+2*i*n+2 ≤ 4*i*y+4*b+n+i*i)
    (jk : j ≤ k) (kb : k ≤ b) (bad : b+u ≤ j+p)
    (l0 : 1 ≤ l) (cnt : j ≤ l*a) (dc : a ≤ d+u)
    (st : a+b < 2*k → a < d+u)
    (cost : (y-u)*l+d*(a-l) ≤ r) :
    u = p ∧ k = j ∧ j = b ∧ a ≤ p+1 ∧ r ≤ (y-u)*l+d*(a-l) := by
  obtain ⟨hn,bb,hp,pb,bp⟩ := band
  have one := par 1
  have two := par 2
  have three := par 3
  have four := par 4
  have ll : l ≤ 3 := by
    by_contra! no
    have := Nat.mul_le_mul_left (y-u) (show 4 ≤ l by omega)
    rw [mul_comm _ 4] at this
    omega
  interval_cases l
  · rw [mul_one] at cost
    rw [one_mul] at cnt
    have := Nat.mul_le_mul (show p+1 ≤ d by omega) (show p ≤ a-1 by omega)
    nlinarith [show 2 ≤ p by omega,show r ≤ y+2*p by omega,show u ≤ p by omega,
      show u+p+1 ≤ a by omega,show p+1 ≤ d by omega,
      Nat.mul_le_mul (show p+1 ≤ d by omega) (show p+u ≤ a-1 by omega),
      show y ≤ y-u+u by omega]
  · rw [mul_comm _ 2] at cost
    have da : 2 ≤ d := by omega
    have ap : 2 ≤ a := by omega
    have z := Nat.mul_le_mul_right (a-2) da
    omega
  rw [mul_comm _ 3] at cost
  have : d*(a-3) = 0 := by omega
  rcases Nat.mul_eq_zero.mp this with h|h <;> omega

/- A deficient first Hall family would leave enough full columns for two disjoint requests in one column. -/
private lemma enough (A : Finset V) (hm : Best H A)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (p : ℕ) (band : RangeOK (Fintype.card V) (monoEdges H A).card p)
    (low : trianglePackingNumber H ≤ p)
    (J : Finset (Sym2 V)) (js : J ⊆ inside H A) :
    J.card ≤ (J.biUnion (choices H Aᶜ)).card + ((monoEdges H A).card-p-1) := by
  classical
  by_contra! no
  let U := J.biUnion (choices H Aᶜ)
  let C := Aᶜ \ U
  have us : U ⊆ Aᶜ := by
    intro v hv
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp h).1
  have cc : C.card = Aᶜ.card-U.card := card_sdiff_of_subset us
  have jk := card_le_card js
  have pb := part H A
  change _ > U.card + _ at no
  have par := fun i => parabola _ _ _ _ _ _ i (size A) (total H A) dense
  have pos : C.Nonempty := by
    apply card_pos.mp
    obtain ⟨_,_,_,_,_⟩ := band
    have := par 4
    omega
  have cover (e) (he : e ∈ J) (v) (hv : v ∈ C) :=
    hit H A (js he) (mem_sdiff.mp hv).1 (fun t => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨e,he,t⟩))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨z,hz,lo⟩ := exists_min_image C (g H A) pos
  obtain ⟨u,hu,_⟩ := cover e he z hz
  let N (v : V) := A.filter fun i => s(v,i) ∈ J
  obtain ⟨w,hw,hi⟩ := exists_max_image A (fun v => (N v).card)
    ⟨u,(mem_filter.mp hu).1⟩
  let a := (N w).card
  let D := nbr H Aᶜ w ∩ C
  have ds : D ⊆ C := inter_subset_right
  have st : a ≤ (nbr H A w).card := card_le_card fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,((ins H A _ _).mp (js (mem_filter.mp h).2)).1⟩
  have across : (nbr H Aᶜ w).card ≤ D.card + U.card := by
    have sub : nbr H Aᶜ w ⊆ D ∪ U := by
      intro v hv
      by_cases h : v ∈ U
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨(mem_filter.mp hv).1,h⟩⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  have deg := (stable H A hm.1 w hw).trans across
  have high (v) (hv : v ∈ D) : a ≤ g H A v := by
    apply card_le_card
    intro i h
    obtain ⟨j,hj,h⟩ := cover _ (mem_filter.mp h).2 _ (ds hv)
    rw [ends,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ((mem_filter.mp hj).2 (((mem_filter.mp (mem_inter.mp hv).1).2 : H.Adj j v).symm)).elim
    exact hj
  have cnt : J.card ≤ g H A z*a := by
    let B (v : V) := (N v).image (fun i => s(v,i))
    have sub : J ⊆ (miss H A z).biUnion B := by
      intro i h
      obtain ⟨v,hv,vi⟩ := cover _ h z hz
      have eq := Sym2.other_spec (Sym2.mem_toFinset.mp vi)
      have hh := (ins H A _ _).mp (eq.symm ▸ js h)
      exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨_,mem_filter.mpr ⟨hh.2.2,eq.symm ▸ h⟩,eq⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    simpa [g] using (sum_le_sum (s := miss H A z) (f := fun v => (B v).card)
      (g := fun _ => a) fun v hv => card_image_le.trans (hi v (mem_filter.mp hv).1))
  have strong : a+(monoEdges H A).card < 2*(inside H A).card → a < D.card+U.card := by
    intro small
    by_contra! h
    have ap : 0 < a := Nat.pos_of_mul_pos_left (show 0 < g H A z*a by omega)
    have t := strict H A hm w hw (by omega) (by omega)
    omega
  have l := charge _ ds _ _ lo high
  rw [cc] at l
  have sum : (∑ v ∈ C, g H A v) + ∑ v ∈ U, g H A v = r H A := sum_sdiff us
  obtain ⟨uc,eq,jb,ab,rr⟩ := hallCalc _ _ _ _ _ _ _ U.card a (g H A z) D.card band par jk
    (by omega) (by omega) (card_pos.mpr ⟨u,hu⟩) cnt (st.trans deg) strong (by omega)
  have full (v) (hv : v ∈ U) : g H A v = 0 :=
    Nat.eq_zero_of_le_zero ((single_le_sum (f := g H A) (fun _ _ => Nat.zero_le _) hv).trans (by omega))
  have eqJ : J = inside H A := eq_of_subset_of_card_le js eq.le
  refine low.not_gt (manyFull H A U us full p uc band.2.2.1 (by have := band.2.2.2.1; omega) ?_)
  intro v hv
  have sub : nbr H A v ⊆ N v := by
    intro i h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,by
      rw [eqJ]; exact (ins H A _ _).mpr ⟨(mem_filter.mp h).2,hv,(mem_filter.mp h).1⟩⟩
  exact (card_le_card sub).trans ((hi v hv).trans ab)

/- Count the missing cells again after exempting any one column. -/
private lemma thin (A : Finset V) (hs : Stable H A) (F : ℕ)
    (hr : ¬ (Aᶜ.card + (F+1)*F ≤ r H A ∧
      (0 < F → ∀ w ∈ Aᶜ, Aᶜ.card + F*F + g H A w ≤ r H A + 1)))
    (J : Finset (Sym2 V)) (sub : J ⊆ inside H A)
    (z : V) (hz : z ∈ Aᶜ \ J.biUnion (choices H Aᶜ)) (hg : g H A z ≤ 1) :
    J.card ≤ (J.biUnion (choices H Aᶜ)).card + F := by
  let U := J.biUnion (choices H Aᶜ)
  let W := Aᶜ \ U
  let g (v : V) := (miss H A v).card
  have wl := le_card_sdiff U Aᶜ
  have js := card_le_card sub
  have ws : W ⊆ Aᶜ := sdiff_subset
  have wr := sum_le_sum_of_subset (f := g) ws
  change _ ≤ U.card + F
  by_contra! bad
  apply hr
  change _ ≤ W.card at wl
  have cover : ∀ v ∈ W, ∀ e ∈ J, ∃ u ∈ miss H A v, u ∈ e.toFinset := by
    intro v hv e he
    exact hit H A (sub he) (ws hv) (fun h => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨e,he,h⟩))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨u,hu,_⟩ := cover z hz e he
  have hub : ∀ i ∈ J, u ∈ i.toFinset := by
    intro i hi
    obtain ⟨w,hw,h⟩ := cover z hz i hi
    rwa [card_le_one.mp hg u hu w hw]
  have deg : J.card ≤ (nbr H Aᶜ u).card := by
    refine le_trans (star_size H A sub hub ?_) (hs u (mem_filter.mp hu).1)
    intro v hv
    obtain ⟨h,_,a⟩ := (ins H A _ _).mp (sub hv)
    exact mem_filter.mpr ⟨a,h⟩
  let D := nbr H Aᶜ u \ U
  have ds : D ⊆ W := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have dl : (nbr H Aᶜ u).card - U.card ≤ D.card := le_card_sdiff _ _
  have s1 := lower_sum D g J.card (by
    intro v hv
    refine star_size H A sub hub ?_
    intro w hw
    obtain ⟨a,ha,ha'⟩ := cover v (ds hv) _ hw
    rw [ends, mem_insert, mem_singleton] at ha'
    rcases ha' with rfl|rfl
    · exact ((mem_filter.mp ha).2 (((mem_filter.mp (mem_sdiff.mp hv).1).2 : H.Adj a v).symm)).elim
    exact ha)
  have s2 := lower_sum (W \ D) g 1 (by
    intro v hv
    obtain ⟨a,ha,_⟩ := cover v (mem_sdiff.mp hv).1 e he
    exact card_pos.mpr ⟨a,ha⟩)
  have mul := Nat.mul_le_mul (show F+1 ≤ D.card by omega) (show F+U.card ≤ J.card-1 by omega)
  have mul2 : (F+1)*(F+U.card) + D.card ≤ D.card * J.card := by
    calc
      _ ≤ D.card * (J.card-1) + D.card := Nat.add_le_add_right mul _
      _ = _ := by rw [← Nat.mul_succ, show (J.card-1).succ = J.card by omega]
  rw [card_sdiff_of_subset ds, mul_one] at s2
  have sums := sum_sdiff (f := g) ds
  rw [Nat.mul_add, Nat.add_mul F 1 U.card, one_mul] at mul2
  change Aᶜ.card + (F+1)*F ≤ ∑ v ∈ Aᶜ, g v ∧ _
  constructor
  · omega
  intro fp w hw
  change _ + g w ≤ (∑ v ∈ Aᶜ, g v) + 1
  have q : ∀ i ∈ W, 1 ≤ g i := by
    intro v hv
    obtain ⟨a,ha,_⟩ := cover v hv e he
    exact card_pos.mpr ⟨a,ha⟩
  have d := charge g (erase_subset_erase w ds) 1 J.card
    (fun i hi => q i (mem_of_mem_erase hi)) (by
      intro i hi
      have h := mem_of_mem_erase hi
      refine star_size H A sub hub ?_
      intro j hj
      obtain ⟨a,ha,ha'⟩ := cover i (ds h) _ hj
      rw [ends,mem_insert,mem_singleton] at ha'
      rcases ha' with rfl|rfl
      · exact ((mem_filter.mp ha).2 (((mem_filter.mp (mem_sdiff.mp h).1).2 : H.Adj a i).symm)).elim
      exact ha)
  have := pred_card_le_card_erase (s := D) (a := w)
  have := pred_card_le_card_erase (s := W) (a := w)
  have mul3 := Nat.mul_le_mul (show F ≤ (D.erase w).card by omega) (show F+U.card ≤ J.card-1 by omega)
  rw [Nat.mul_add] at mul3
  have := Nat.le_mul_of_pos_left U.card fp
  have := sum_le_sum_of_subset (f := g) (erase_subset_erase w ws)
  have := sum_erase_add _ g hw
  rw [mul_one] at d
  omega

private lemma first (A : Finset V) (hm : Minimum H A) [Nonempty V] (d : ℕ)
    (bound : ∀ J ⊆ inside H A, J.card ≤ (J.biUnion (choices H Aᶜ)).card + d)
    (short : trianglePackingNumber H < (inside H A).card) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∃ s U,
      Stage H A G s ∧ (inside G A).card ≤ d ∧ U ⊆ Aᶜ ∧ U.card = s ∧
      (∀ v ∈ U, ∀ w ∈ U, g G A v = 2 → g G A w = 2 →
        miss G A v = miss G A w → v = w) ∧
      (∀ v ∈ U, ∃ e ∈ inside H A, v ∈ choices H Aᶜ e) ∧
      (∀ v ∈ Aᶜ, g G A v = g H A v + if v ∈ U then 2 else 0) ∧
      (∀ v ∈ Aᶜ, (if v ∈ U then 2 else 1) ≤ g G A v) ∧
      ((Aᶜ.card + (inside G A).card*((inside G A).card-1) ≤ r H A ∧
        (1 < (inside G A).card → ∀ w ∈ Aᶜ, Aᶜ.card + ((inside G A).card-1)*((inside G A).card-1) +
          g H A w ≤ r H A+1)) ∨
       ∀ v ∈ Aᶜ, 2 ≤ g G A v) := by
  let E := inside H A
  let L := choices H Aᶜ
  obtain ⟨S,sub,f,fi,ok,lower,top,block⟩ :=
    maximal E L d bound
  obtain ⟨G,dec,a,remain,q⟩ := assigned H A S f sub fi ok
  let U := S.image f
  have us : U ⊆ Aᶜ := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (ok e he)).1
  have uc : U.card = S.card := card_image_iff.mpr fi
  have sc : S.card < E.card := by have := a.pack; unfold E; omega
  refine ⟨G,dec,S.card,U,a,by have := a.count; unfold E at lower; omega,us,uc,?_,?_,q,?_,?_⟩
  · have eq (e) (he : e ∈ S) (h : g G A (f e) = 2) : e.toFinset = miss G A (f e) := by
      apply eq_of_subset_of_card_le (remain e he)
      unfold g at h
      rw [h]
      induction e using Sym2.ind with
      | h a b =>
        have ne := ((ins H A _ _).mp (sub he)).1.ne
        simp [ends,ne]
    intro v hv w hw a b h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    rw [← eq _ hi a,← eq _ hj b] at h
    exact congrArg f (Sym2.ext fun x => by simpa using
      (show x ∈ i.toFinset ↔ x ∈ j.toFinset by rw [h]))
  · intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact ⟨e,sub he,ok e he⟩
  · intro v hv
    rw [q v hv]
    by_cases h : v ∈ U
    · rw [ite_eq_left h,ite_eq_left h]; omega
    obtain ⟨e,he,hn⟩ := not_subset.mp (show ¬ E ⊆ S from fun t => sc.not_ge (card_le_card t))
    obtain ⟨u,hu,_⟩ := hit H A he hv (fun t => h (block e he hn t))
    have l : 1 ≤ g H A v := card_pos.mpr ⟨u,hu⟩
    rw [ite_eq_right h]
    omega
  apply or_iff_not_imp_left.mpr
  intro small v hv
  rw [q v hv]
  by_cases h : v ∈ U
  · rw [ite_eq_left h]; omega
  by_contra! no
  let F := (inside G A).card-1
  have eq : S.card + F + 1 = E.card := by
    have c := a.count
    change _ = E.card at c
    unfold F
    omega
  have r0 : ¬ (Aᶜ.card + (F+1)*F ≤ r H A ∧
      (0 < F → ∀ w ∈ Aᶜ, Aᶜ.card + F*F + g H A w ≤ r H A + 1)) := by
    intro h
    apply small
    rw [show (inside G A).card = F+1 by have := a.count; unfold F E at *; omega]
    simpa using h
  have bound : ∀ J ⊆ E, J.card ≤ (J.biUnion L).card + F := by
    intro J hj
    by_cases w : v ∈ J.biUnion L
    · have sd : (J ∩ S).image f ⊆ (J.biUnion L).erase v := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        obtain ⟨ij,is⟩ := mem_inter.mp hi
        exact mem_erase.mpr ⟨fun t => h (mem_image.mpr ⟨_,is,t⟩),mem_biUnion.mpr ⟨i,ij,ok i is⟩⟩
      have c := card_le_card sd
      rw [card_image_iff.mpr (fi.mono (by intro i h; exact (mem_inter.mp h).2))] at c
      have := card_erase_add_one w
      have := card_union_add_card_inter J S
      have := card_le_card (union_subset hj sub)
      omega
    exact thin H A (stable H A hm) F r0 J hj v (mem_sdiff.mpr ⟨hv,w⟩) (by omega)
  obtain ⟨R,t,i,j,k,l⟩ := hall E L F bound
  have := top R t i j k
  omega

private lemma pairSum (A : Finset V) (bl : Block H Aᶜ Aᶜᶜ)
    {u v : V} (he : s(u,v) ∈ inside H Aᶜ) : A.card ≤ g H A u + g H A v := by
  have t : A ⊆ miss H A u ∪ miss H A v := by
    intro w hw
    have := bl _ he w (by simpa using hw)
    simp only [choices,compl_compl,mem_filter,hw,true_and,ends,forall_mem_insert,
      mem_singleton,forall_eq] at this
    simp only [miss,mem_union,mem_filter,hw,true_and]
    exact or_iff_not_imp_left.mpr fun h => fun t => this ⟨(not_not.mp h).symm,t.symm⟩
  exact (card_le_card t).trans (card_union_le _ _)

private lemma edgeBound (A : Finset V) (bl : Block H Aᶜ Aᶜᶜ)
    (f : V → ℕ) (hi : ∀ v ∈ Aᶜ, g H A v ≤ f v+2)
    {u v : V} (he : s(u,v) ∈ inside H Aᶜ) :
    A.card ≤ f u + f v + 4 ∧ f u + f v ≤ ∑ i ∈ Aᶜ, f i := by
  obtain ⟨a,h,k⟩ := (ins H Aᶜ _ _).mp he
  have l := sum_le_sum_of_subset (f := f) (show ({u,v} : Finset V) ⊆ Aᶜ from insert_subset h (singleton_subset_iff.mpr k))
  rw [sum_pair a.ne] at l
  exact ⟨by have := pairSum H A bl he; have := hi u h; have := hi v k; omega,l⟩

private lemma baseSum (A U : Finset V) (us : U ⊆ Aᶜ)
    (hi : ∀ v ∈ Aᶜ, (if v ∈ U then 2 else 1) ≤ g H A v) :
    r H A = (∑ i ∈ Aᶜ, (g H A i - if i ∈ U then 2 else 1)) + (Aᶜ.card + U.card) := by
  have q : ∀ i ∈ Aᶜ, g H A i = (g H A i - if i ∈ U then 2 else 1) +
      (1 + if i ∈ U then 1 else 0) := by
    intro i h
    have := hi i h
    split_ifs at * <;> omega
  unfold r
  rw [sum_congr rfl q,sum_add_distrib,sum_add_distrib]
  simp [inter_eq_right.mpr us]

private lemma nonemptyBound (A : Finset V) (bl : Block H Aᶜ Aᶜᶜ)
    (f : V → ℕ) (hi : ∀ v ∈ Aᶜ, g H A v ≤ f v+2)
    (pos : 0 < (inside H Aᶜ).card) : A.card ≤ (∑ i ∈ Aᶜ, f i)+4 := by
  obtain ⟨e,he⟩ := card_pos.mp pos
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨x,y⟩ := edgeBound H A bl f hi he
    omega

private lemma medium (n b r x y p s e t E : ℕ) (hn : 14 ≤ n)
    (room : n ≥ 19 ∨ (b = 7 ∧ r+7 ≤ n) ∨ (b = 8 ∧ r+6 ≤ n) ∨ (b = 9 ∧ r+6 ≤ n ∧ r+y ≤ 21))
    (old : 7*n ≤ 18*b) (bb : 2*b ≤ n) (sz : x+y=n)
    (p0 : 2*p < b) (p1 : b ≤ 2*p+2) (k : b ≤ 2*(s+e)) (star : y+e*(e-1) ≤ r)
    (rev : 4*r+4*y+1 ≤ 4*b+3*n)
    (par : ∀ i : ℕ, 4*r+2*i*n+2 ≤ 4*i*y+4*b+n+i*i)
    (ts : s+t ≤ p) (e0 : 0 < e) (eq : E+y = r+s) :
    let j := b-(p+e)+t
    2 ≤ j ∧ (4 ≤ j ∨ 2*E+12+3*t < 3*x) ∧ E+8+2*t < 2*x ∧
    ((t = 0 ∧ (4 ≤ j ∨ E+4 ≤ x) ∧ E+5 < x+j) ∨
     (2 ≤ e ∧ r+5+t < x+y+(e-1)*(e-1) ∧
       (E+5+t < x+j ∨ (r+6+t < x+y+(e-1)*(e-1) ∧ E+6+t < x+2*j)))) := by
  dsimp only
  have a := par 0
  have c := par 1
  have d := tangent e 1 3
  have f := tangent e 1 4
  by_cases ub : 24 ≤ n
  · have := tangent e 1 5
    have := tangent e 1 6
    have := tangent e 1 2
    have := tangent (e-1) 0 1
    have := tangent (e-1) 0 2
    simp only [Nat.sub_zero, zero_mul] at *
    by_cases small : e ≤ 3
    · interval_cases e <;> omega
    omega
  have : e ≤ 3 := by omega
  have : 7 ≤ b := by omega
  have : b ≤ 11 := by omega
  by_cases large : 19 ≤ n
  · have : 8 ≤ b := by omega
    clear room
    interval_cases e <;> interval_cases b <;> omega
  rcases room with a|⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a,v⟩
  · omega
  all_goals interval_cases e <;> omega

private lemma hub (A : Finset V) (J : Finset (Sym2 V)) (js : J ⊆ inside H A)
    (f : V → ℕ) (D : ℕ) (hi : ∀ a b, s(a,b) ∈ J → D ≤ f a + f b)
    (cnt : 2 ≤ J.card) (sm : (∑ i ∈ A, f i) < 2*D)
    (alt : 4 ≤ J.card ∨ 2*(∑ i ∈ A, f i) < 3*D) :
    ∃ w ∈ A, ∀ e ∈ J, w ∈ e.toFinset := by
  by_contra! no
  rcases alt with n|n
  · obtain ⟨e,he,i,hi',dis⟩ := pair H A J js n
      (fun a ha h => by obtain ⟨v,hv,m⟩ := no a ha; exact m (h v hv))
    induction e using Sym2.ind with
    | h a b =>
    induction i using Sym2.ind with
    | h c d =>
    obtain ⟨ab,ha,hb⟩ := (ins H A _ _).mp (js he)
    obtain ⟨cd,hc,hd⟩ := (ins H A _ _).mp (js hi')
    rw [ends,ends] at dis
    have q := sum_le_sum_of_subset (f := f)
      (union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
        (insert_subset hc (singleton_subset_iff.mpr hd)))
    rw [sum_union dis,sum_pair ab.ne,sum_pair cd.ne] at q
    have := hi _ _ he
    have := hi _ _ hi'
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < J.card by omega)
  induction e using Sym2.ind with
  | h u v =>
  obtain ⟨_,hu,hv⟩ := (ins H A _ _).mp (js he)
  obtain ⟨w,hw,mx⟩ := exists_max_image A f ⟨u,hu⟩
  have fw : D ≤ 2*f w := by have := mx u hu; have := mx v hv; have := hi _ _ he; omega
  obtain ⟨i,h,wn⟩ := no w hw
  induction i using Sym2.ind with
  | h a b =>
  obtain ⟨ab,ha,hb⟩ := (ins H A _ _).mp (js h)
  rw [ends] at wn
  have q := sum_le_sum_of_subset (f := f)
    (insert_subset hw (insert_subset ha (singleton_subset_iff.mpr hb)))
  rw [sum_insert wn,sum_pair ab.ne] at q
  have := hi _ _ h
  omega

private lemma leaves (A U : Finset V)
    (un : ∀ v ∈ U, ∀ w ∈ U, g H A v = 2 → g H A w = 2 → miss H A v = miss H A w → v = w)
    (f : V → ℕ) (eq : ∀ v ∈ Aᶜ, g H A v = f v + if v ∈ U then 2 else 1)
    (L : Finset V) (ls : L ⊆ Aᶜ) (w : V)
    (crossing : g H A w+2 ≤ A.card)
    (cover : ∀ i ∈ L, A ⊆ miss H A w ∪ miss H A i) :
    L.card ≤ (∑ i ∈ L, f i) + 1 := by
  have q (i) (hi : i ∈ L) (fi : f i = 0) :
      i ∈ U ∧ g H A i = 2 ∧ miss H A i = A \ miss H A w := by
    have ss : A \ miss H A w ⊆ miss H A i := by
      intro v hv
      exact (mem_union.mp (cover i hi (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
    have a := card_le_card ss
    have b := le_card_sdiff (miss H A w) A
    have c := eq i (ls hi)
    unfold g at *
    split at c
    · exact ⟨by assumption,by omega,eq_of_subset_of_card_le ss (by omega) |>.symm⟩
    omega
  let Z := L.filter fun i => f i = 0
  have z : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,b,c⟩ := q i (mem_filter.mp hi).1 (mem_filter.mp hi).2
    obtain ⟨d,e,h⟩ := q j (mem_filter.mp hj).1 (mem_filter.mp hj).2
    exact un _ a _ d b e (c.trans h.symm)
  have k := lower_sum (L \ Z) f 1 (by
    intro i hi
    exact Nat.pos_of_ne_zero fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
  have := k.trans (sum_le_sum_of_subset (show L \ Z ⊆ L from sdiff_subset))
  have := le_card_sdiff Z L
  omega

/- Use the second Hall family to force a star and charge its leaves. -/
private lemma second (A U : Finset V)
    (un : ∀ v ∈ U, ∀ w ∈ U, g H A v = 2 → g H A w = 2 → miss H A v = miss H A w → v = w)
    (f : V → ℕ) (eq : ∀ v ∈ Aᶜ, g H A v = f v + if v ∈ U then 2 else 1)
    (st : ∀ v ∈ Aᶜ, (nbr H Aᶜ v).card+f v ≤ A.card)
    (J : Finset (Sym2 V)) (js : J ⊆ inside H Aᶜ)
    (t j E : ℕ) (cnt : j ≤ J.card) (big : 2 ≤ j)
    (tc : (J.biUnion (choices H Aᶜᶜ)).card = t)
    (tot : ∑ i ∈ Aᶜ, f i = E)
    (alt : 4 ≤ j ∨ 2*E+12+3*t < 3*A.card) (sm : E+8+2*t < 2*A.card)
    (cases' : (t = 0 ∧ (4 ≤ j ∨ E+4 ≤ A.card) ∧ E+5 < A.card+j) ∨
      ∀ w ∈ Aᶜ, f w+4+t < A.card ∧
        (E+5+t < A.card+j ∨ (f w+5+t < A.card ∧ E+6+t < A.card+2*j))) : False := by
  let T := J.biUnion (choices H Aᶜᶜ)
  have cover (w i) (h : s(w,i) ∈ J) : A ⊆ (miss H A w ∪ miss H A i) ∪ T := by
    intro v hv
    by_cases q : v ∈ miss H A w ∪ miss H A i
    · exact mem_union_left _ q
    simp only [mem_union,miss,mem_filter,hv,true_and,not_or,not_not] at q
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨_,h,?_⟩
    simp [choices,ends,hv,q.1.symm,q.2.symm]
  have hi (w) (h : w ∈ Aᶜ) : g H A w ≤ f w+2 := by rw [eq w h]; split <;> omega
  have pay (w i) (h : s(w,i) ∈ J) : A.card-t-4 ≤ f w+f i := by
    have q := (card_le_card (cover w i h)).trans
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
    change A.card ≤ g H A w + g H A i + (J.biUnion (choices H Aᶜᶜ)).card at q
    obtain ⟨_,hw,hi'⟩ := (ins H Aᶜ _ _).mp (js h)
    have := hi w hw
    have := hi i hi'
    omega
  obtain ⟨w,hw,h⟩ := hub H Aᶜ J js f _ pay (by omega) (by omega) (by omega)
  let L := Aᶜ.filter fun i => s(w,i) ∈ J
  have ls : L ⊆ Aᶜ := filter_subset _ _
  have jl := cnt.trans (star_size H _ js h (B := L)
    (fun i hi => mem_filter.mpr ⟨((ins H Aᶜ _ _).mp (js hi)).2.2,hi⟩))
  have nw : w ∉ L := by
    intro hh
    exact H.loopless.irrefl w ((ins H _ _ _).mp (js (mem_filter.mp hh).2)).1
  have sum := sum_le_sum_of_subset (f := f) (insert_subset hw ls)
  rw [sum_insert nw] at sum
  have bound : f w+4+t ≤ A.card := by
    rcases cases' with ⟨a,b,_⟩|q
    · have sub : L ⊆ nbr H Aᶜ w := by
        intro i hi
        exact mem_filter.mpr ⟨ls hi,((ins H _ _ _).mp (js (mem_filter.mp hi).2)).1⟩
      have := card_le_card sub
      have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hw
      have := st w hw
      omega
    exact (q w hw).1.le
  by_cases tight : f w+4+t = A.card
  · rcases cases' with ⟨a,_,b⟩|q
    · have empty : T = ∅ := card_eq_zero.mp (tc.trans a)
      have := leaves H A U un f eq L ls w (by have := hi w hw; omega) (by
        intro i hv
        simpa only [empty,union_empty] using cover w i (mem_filter.mp hv).2)
      omega
    exact (q w hw).1.ne tight
  have q := lower_sum L f (A.card-t-4-f w)
    (fun i hv => by have := pay w i (mem_filter.mp hv).2; omega)
  have aux := Nat.mul_le_mul_right (A.card-t-4-f w-1) (show 1 ≤ L.card by omega)
  have key : E+5+t ≥ A.card+j := by
    rw [one_mul] at aux
    have eq' := Nat.mul_succ L.card (A.card-t-4-f w-1)
    rw [show (A.card-t-4-f w-1).succ = A.card-t-4-f w by omega] at eq'
    omega
  rcases cases' with ⟨_,_,a⟩|h'
  · omega
  obtain ⟨_,a|⟨a,b⟩⟩ := h' w hw
  · omega
  have k := Nat.mul_le_mul_right (A.card-t-4-f w) jl
  have aux' := Nat.mul_le_mul_left (j-1) (show 2 ≤ A.card-t-4-f w by omega)
  rw [Nat.sub_mul j 1 (A.card-t-4-f w),one_mul] at aux'
  omega

private lemma joint (A : Finset V) (hm : Best H A)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (p : ℕ) (band : RangeOK (Fintype.card V) (monoEdges H A).card p)
    (hn : 14 ≤ Fintype.card V)
    (room : 19 ≤ Fintype.card V ∨
      ((monoEdges H A).card = 7 ∧ r H A+7 ≤ Fintype.card V) ∨
      ((monoEdges H A).card = 8 ∧ r H A+6 ≤ Fintype.card V) ∨
      ((monoEdges H A).card = 9 ∧ r H A+6 ≤ Fintype.card V ∧ r H A+Aᶜ.card ≤ 21))
    (old : 7*Fintype.card V ≤ 18*(monoEdges H A).card)
    (bb : 2*(monoEdges H A).card ≤ Fintype.card V) :
    SatisfiesDBTL H := by
  by_contra no
  have bad := fail H A no
  have pb := part H A
  have := hm.2.1
  have := band.2.2.2
  have low : trianglePackingNumber H ≤ p := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨G,dec,s,U,c,bd,sub,uc,un,_,cap,base,alt⟩ :=
    first H A hm.1 _ (enough H A hm dense p band low) (by omega)
  obtain ⟨J,d,t,u,v⟩ := free G Aᶜ
  have pk := u.pack
  have pk' := c.pack
  have t1 := u.count
  rw [c.other] at t1
  have t2 := c.count
  have w := u.budget
  rw [swapR,swapR,c.budget] at w
  have sz := size A
  have par := fun i => parabola _ _ _ _ _ _ i sz (total H A) dense
  rcases alt with thin|thick
  · have rev := parabola _ _ _ _ _ _ 1 (size Aᶜ) (total H Aᶜ) dense
    rw [swapR,flip,compl_compl] at rev
    let f (i : V) := g G A i - (if i ∈ U then 2 else 1)
    have feq (i) (h : i ∈ Aᶜ) : g G A i = f i + if i ∈ U then 2 else 1 :=
      (Nat.sub_add_cancel (base i h)).symm
    have eq : r G A = (∑ i ∈ Aᶜ, f i)+(Aᶜ.card+U.card) := baseSum G A U sub base
    have pay := c.budget
    let D (i : V) := if i ∈ U then 2 else 0
    have st := debit H c (slack0 H Aᶜ (flipMin H A hm.1)) (d := D) (fun i h => (cap i h).le)
    have strong (i) (h : i ∈ Aᶜ) : (nbr G Aᶜ i).card + f i ≤ A.card := by
      have l := st i h
      rw [compl_compl] at l
      have z := feq i h
      clear * - l z
      unfold D at l
      split_ifs at z l <;> omega
    let F := (inside G Aᶜ).card-(p-s)-1
    have bound : ∀ R ⊆ inside G Aᶜ, R.card ≤ (R.biUnion (choices G Aᶜᶜ)).card + F := by
      intro R rs
      by_contra! h
      let q := (R.biUnion (choices G Aᶜᶜ)).card
      change q+F < R.card at h
      have rwc := card_le_card rs
      unfold F at h
      rw [c.other] at rwc h
      obtain ⟨cnt,alt',sm,cases'⟩ := medium _ _ _ _ _ p s (inside G A).card q
        (∑ i ∈ Aᶜ, f i) hn room old bb sz (by omega) (by omega) (by omega) thin.1 (by omega) par
          (by omega) (by omega) (by omega)
      refine second G A U un f feq strong R rs q
        ((monoEdges H A).card-(p+(inside G A).card)+q) _ (by omega) cnt rfl rfl alt' sm ?_
      apply cases'.imp_right
      rintro ⟨ee,a,b⟩ i hi
      have exc := thin.2 ee i hi
      have fk : f i ≤ g H A i := by
        have ca := cap i hi
        have z := feq i hi
        clear * - ca z
        split_ifs at ca z <;> omega
      clear * - exc fk a b
      omega
    obtain ⟨S,ss,i,inj,ok,sc⟩ := hall _ _ F bound
    obtain ⟨K,_,st',_,_⟩ := assigned G Aᶜ S i ss inj ok
    have := st'.pack
    unfold F at sc
    rw [c.other] at sc
    omega
  let f (i : V) := g J A i - 2
  have q := nonemptyBound J A v f (by intros; unfold f; omega) (by omega)
  have eq : (∑ i ∈ Aᶜ, f i) + 2*Aᶜ.card = r J A := by
    rw [mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_congr rfl fun i h => Nat.sub_add_cancel ((thick i h).trans (inc G u.le A i))
  have := par 1
  omega

/-- A strictly dense graph on `n ≥ 19` vertices satisfies DBTL when `2b ≤ n`, where `b` is its
--bipartite deletion number. This lowers the onset `n ≥ 75` of `dbtl_of_n_ge_two_tau_bip_ge_75`.
--It is a special case of `dbtl_of_n_ge_two_tau_bip_margin`, which has no edge floor from `n = 19` on. -/
theorem dbtl_of_n_ge_two_tau_bip_ge_19 (hn : 19 ≤ Fintype.card V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 2*(monoEdges H A).card ≤ Fintype.card V) : SatisfiesDBTL H := by
  obtain ⟨B,hb⟩ := w
  obtain ⟨A,h⟩ := bestCut H
  have := h.1 B
  by_cases small : 18*(monoEdges H A).card < 7*Fintype.card V
  · exact dbtl_of_seven_n_gt_eighteen_tau_bip H (by omega) dense ⟨A,small⟩
  exact joint H A h dense (((monoEdges H A).card-1)/2) (by unfold RangeOK; omega) (by omega) (.inl hn) (by omega) (by omega)

private lemma blocked (A : Finset V) (p : trianglePackingNumber H = 0) : Block H A Aᶜ := by
  intro i hi z _ ok
  obtain ⟨_,_,a⟩ := step H A i hi z ok
  have := a.pack
  omega

/- Spend one request at v and another at a full column z, sparing i if possible. -/
private lemma reserve (A : Finset V) (p : trianglePackingNumber H ≤ 2)
    (k : 3 ≤ (inside H A).card) {z : V} (hz : z ∈ Aᶜ) (full : g H A z = 0)
    {e : Sym2 V} (he : e ∈ inside H A) {v : V} (vz : v ≠ z) (ok : v ∈ choices H Aᶜ e)
    (i : Sym2 V) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      Block G A Aᶜ ∧ Block G Aᶜ Aᶜᶜ ∧ inside G Aᶜ = inside H Aᶜ ∧
      (i ∈ inside H A → i ≠ e → i ∈ inside G A) ∧
      ∀ w ∈ Aᶜ, w ≠ z → miss G A w = miss H A w ∪ if w = v then e.toFinset else ∅ := by
  obtain ⟨J,d,a⟩ := step H A e he v ok
  have c := card_erase_add_one he
  rw [← a.erase] at c
  obtain ⟨t,ht,ne⟩ := exists_mem_ne (s := inside J A) (by omega) i
  have f : g J A z = 0 := by rw [a.col z hz,ite_eq_right vz.symm,full]
  obtain ⟨G,dec,b⟩ := step J A t ht z (fullChoice J A hz f ht)
  have no : trianglePackingNumber G = 0 := by have := a.pack; have := b.pack; omega
  refine ⟨G,dec,blocked G A no,blocked G Aᶜ no,b.other.trans a.other,?_,?_⟩
  · rw [b.erase,a.erase]
    exact fun h n => mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨n,h⟩⟩
  intro w hw wn
  rw [b.exactMiss w hw,ite_eq_right wn,union_empty,a.exactMiss w hw]

private lemma unionMiss (A : Finset V) (bl : Block H Aᶜ Aᶜᶜ)
    {u v : V} (he : s(u,v) ∈ inside H Aᶜ) : A ⊆ miss H A u ∪ miss H A v := by
  intro w hw
  have := bl _ he w (by simpa using hw)
  simp only [choices,compl_compl,mem_filter,hw,true_and,ends,forall_mem_insert,
    mem_singleton,forall_eq] at this
  simp only [miss,mem_union,mem_filter,hw,true_and]
  exact or_iff_not_imp_left.mpr fun h => fun t => this ⟨(not_not.mp h).symm,t.symm⟩

/- When the two missing sets have total size at most x-2, the request
at v must account for the entire common neighbourhood of w and u. -/
private lemma common (A : Finset V) (p : trianglePackingNumber H ≤ 2)
    (k : 3 ≤ (inside H A).card) {z : V} (hz : z ∈ Aᶜ) (full : g H A z = 0)
    {w u : V} (wz : w ≠ z) (uz : u ≠ z) (adj : s(w,u) ∈ inside H Aᶜ)
    (bound : g H A w + g H A u + 2 ≤ A.card)
    {e : Sym2 V} (he : e ∈ inside H A) {v : V} (vz : v ≠ z) (ok : v ∈ choices H Aᶜ e) :
    (v = w ∨ v = u) ∧ A \ (miss H A w ∪ miss H A u) = e.toFinset ∧
      Disjoint (miss H A w) (miss H A u) := by
  obtain ⟨G,_,_,bl,h,_,q⟩ := reserve H A p k hz full he vz ok e
  obtain ⟨_,hw,hu⟩ := (ins H Aᶜ _ _).mp adj
  have sub := unionMiss G A bl (h.symm ▸ adj : s(w,u) ∈ inside G Aᶜ)
  rw [q _ hw wz,q _ hu uz] at sub
  have c := card_union_le (miss H A w) (miss H A u)
  unfold g at bound
  have touch : v = w ∨ v = u := by
    by_contra! no
    rw [ite_eq_right no.1.symm,ite_eq_right no.2.symm,union_empty,union_empty] at sub
    have := card_le_card sub
    omega
  have ss : A \ (miss H A w ∪ miss H A u) ⊆ e.toFinset := by
    intro x hx
    have := sub (mem_sdiff.mp hx).1
    have := (mem_sdiff.mp hx).2
    simp only [mem_union] at *
    split_ifs at * <;> grind
  have t : e.toFinset.card ≤ 2 := by induction e using Sym2.ind; rw [ends]; exact card_le_two
  have l := le_card_sdiff (miss H A w ∪ miss H A u) A
  have := card_le_card ss
  exact ⟨touch,eq_of_subset_of_card_le ss (by omega),card_union_eq_card_add_card.mp (by omega)⟩

private lemma noMixed (A : Finset V) (p : trianglePackingNumber H ≤ 2)
    (k : 3 ≤ (inside H A).card) {z : V} (hz : z ∈ Aᶜ) (full : g H A z = 0)
    {w u : V} (wz : w ≠ z) (uz : u ≠ z) (adj : s(w,u) ∈ inside H Aᶜ)
    (bound : g H A w + g H A u + 2 ≤ A.card)
    {e : Sym2 V} (he : e ∈ inside H A) (ok : w ∈ choices H Aᶜ e)
    {v : V} (hv : v ∈ Aᶜ) (vz : v ≠ z) (vw : v ≠ w) (vu : v ≠ u) (small : g H A v ≤ 1) :
    False := by
  have rule := @common _ _ _ H _ A p k z hz full w u wz uz adj bound
  obtain ⟨_,eq,dis⟩ := rule he wz ok
  have thin (i) (hi : i ∈ inside H A) : ∃ t ∈ miss H A v, t ∈ i.toFinset :=
    hit H A hi hv (fun h => (rule hi vz h).1.elim vw vu)
  obtain ⟨i,hi,ne⟩ := exists_mem_ne (s := inside H A) (by omega) e
  have no (a : V) (az : a ≠ z) : a ∉ choices H Aᶜ i := by
    intro h
    have q := (rule hi az h).2.1
    apply ne
    apply Sym2.ext
    intro x
    simpa using (show x ∈ i.toFinset ↔ x ∈ e.toFinset by rw [← q,eq])
  obtain ⟨_,hw,hu⟩ := (ins H Aᶜ _ _).mp adj
  obtain ⟨a,ha,ai⟩ := hit H A hi hw (no _ wz)
  obtain ⟨b,hb,bi⟩ := hit H A hi hu (no _ uz)
  obtain ⟨t,ht,te⟩ := thin e he
  obtain ⟨l,hl,li⟩ := thin i hi
  rw [← card_le_one.mp small t ht l hl] at li
  rw [← eq,mem_sdiff,mem_union] at te
  have ab : a ≠ b := fun h => Finset.disjoint_left.mp dis ha (h.symm ▸ hb)
  induction i using Sym2.ind
  simp only [ends,mem_insert,mem_singleton] at ai bi li
  grind

private lemma outside (A U : Finset V) (s : U.card ≤ 2) (c : 2 ≤ (inside H A).card) :
    ∃ w u, s(w,u) ∈ inside H A ∧ u ∉ U := by
  by_contra! no
  have eq (i) (hi : i ∈ inside H A) : i.toFinset = U := by
    induction i using Sym2.ind with
    | h a b =>
      have ab := ((ins H A _ _).mp hi).1.ne
      rw [ends]
      exact eq_of_subset_of_card_le
        (insert_subset (no b a (by rwa [Sym2.eq_swap])) (singleton_subset_iff.mpr (no a b hi)))
        (by simpa [ab] using s)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp c
  apply ne
  apply Sym2.ext
  intro x
  simpa using (show x ∈ a.toFinset ↔ x ∈ b.toFinset by rw [eq a ha,eq b hb])

private lemma mixed (A U : Finset V) (p : trianglePackingNumber H ≤ 2)
    (y : 4 ≤ Aᶜ.card) (k : 3 ≤ (inside H A).card)
    (j : 2 ≤ (inside H Aᶜ).card) (rr : r H A + 5 ≤ A.card + Aᶜ.card) (uc : U.card = 2)
    (used : ∀ v ∈ U, ∃ e ∈ inside H A, v ∈ choices H Aᶜ e)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Stage H A G 2)
    (q : ∀ v ∈ Aᶜ, g G A v = g H A v + if v ∈ U then 2 else 0)
    (base : ∀ v ∈ Aᶜ, (if v ∈ U then 2 else 1) ≤ g G A v) : False := by
  obtain ⟨w,u,adj,un⟩ := outside H Aᶜ U uc.le j
  obtain ⟨a,hw,hu⟩ := (ins H Aᶜ _ _).mp adj
  have l := pairSum G A (blocked G Aᶜ (by have := c.pack; omega))
    (show s(w,u) ∈ inside G Aᶜ by rwa [c.other])
  rw [q w hw,q u hu,ite_eq_right un] at l
  let C := Aᶜ \ {w,u}
  have sub : ({w,u} : Finset V) ⊆ Aᶜ := insert_subset hw (singleton_subset_iff.mpr hu)
  have size : C.card + 2 = Aᶜ.card := by simp [C,card_sdiff_of_subset sub,a.ne]; omega
  have sum : (∑ i ∈ C, g H A i) + (g H A w + g H A u) = r H A := by
    simpa only [r,C,sum_pair a.ne] using sum_sdiff (f := g H A) sub
  have low : A.card ≤ g H A w + g H A u + 2 := by split at l <;> omega
  obtain ⟨z,hz,f⟩ : ∃ z ∈ C, g H A z = 0 := by
    by_contra! no
    have := lower_sum C (g H A) 1 (fun i h => Nat.pos_of_ne_zero (no i h))
    omega
  have zu (t) (ht : t ∈ C) (h : g H A t = 0) : t ∈ U := by
    by_contra n
    have hv := (mem_sdiff.mp ht).1
    have b := base _ hv
    rw [q t hv,ite_eq_right n,ite_eq_right n] at b
    omega
  have big : Aᶜ.card ≤ (∑ i ∈ C, g H A i) + 3 := by
    have t := lower_sum (C \ U) (g H A) 1 (fun i h =>
      Nat.pos_of_ne_zero (fun e => (mem_sdiff.mp h).2 (zu _ (mem_sdiff.mp h).1 e)))
    have := t.trans (sum_le_sum_of_subset (show C \ U ⊆ C from sdiff_subset))
    have := le_card_sdiff U C
    by_cases wn : w ∈ U
    · have h : U ⊆ C → False := fun h => (mem_sdiff.mp (h wn)).2 (by simp)
      have ne : (C ∩ U).card < U.card := card_lt_card
        ⟨inter_subset_right, fun i => h (i.trans inter_subset_left)⟩
      have := card_sdiff_add_card_inter C U
      omega
    rw [ite_eq_right wn] at l
    omega
  have wn : w ∈ U := by by_contra n; rw [ite_eq_right n] at l; omega
  obtain ⟨e,he,ok⟩ := used _ wn
  obtain ⟨v,hv,small⟩ : ∃ v ∈ C.erase z, g H A v ≤ 1 := by
    by_contra! no
    have t := lower_sum (C.erase z) (g H A) 2 no
    have := t.trans (sum_le_sum_of_subset (erase_subset _ _))
    have := card_erase_add_one hz
    omega
  obtain ⟨vz,hv⟩ := mem_erase.mp hv
  simp only [C,mem_sdiff,mem_insert,mem_singleton,not_or] at hz hv
  exact noMixed H A p k hz.1 f (Ne.symm hz.2.1) (Ne.symm hz.2.2) adj (by omega)
    he ok hv.1 vz hv.2.1 hv.2.2 small

/- At most one of the opposite requests can have a singleton list. -/
private lemma forced (A : Finset V) (x : 7 ≤ A.card)
    (cnt : 2 ≤ (inside H Aᶜ).card) (p : trianglePackingNumber H ≤ 1)
    (tot : r H A ≤ Aᶜ.card+4) (lo : ∀ i ∈ Aᶜ, 1 ≤ g H A i)
    (hi : ∀ i ∈ Aᶜ, g H A i ≤ 4) : False := by
  let f (i : V) := g H A i - 1
  have sm : ∑ i ∈ Aᶜ, f i ≤ 4 := by
    have eq : (∑ i ∈ Aᶜ, f i) + Aᶜ.card = r H A := by
      conv_lhs => rhs; rw [← mul_one Aᶜ.card,← smul_eq_mul,← sum_const]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i h => Nat.sub_add_cancel (lo i h)
    omega
  have one (i) (h : i ∈ Aᶜ) : g H A i = f i+1 := (Nat.sub_add_cancel (lo i h)).symm
  have lists (w u : V) :
      A.card ≤ g H A w + g H A u + (choices H Aᶜᶜ s(w,u)).card := by
    have sub : A ⊆ (miss H A w ∪ miss H A u) ∪ choices H Aᶜᶜ s(w,u) := by
      intro i h
      simp only [mem_union,miss,choices,compl_compl,mem_filter,h,true_and,ends,forall_mem_insert,
        mem_singleton,forall_eq]
      by_cases a : H.Adj w i
      · by_cases b : H.Adj u i
        · exact .inr ⟨a.symm,b.symm⟩
        exact .inl (.inr b)
      exact .inl (.inl a)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have pos (e) (he : e ∈ inside H Aᶜ) : (choices H Aᶜᶜ e).Nonempty := by
    induction e using Sym2.ind with
    | h w u =>
    obtain ⟨a,hw,hu⟩ := (ins H Aᶜ _ _).mp he
    have q := sum_le_sum_of_subset (f := f) (show ({w,u} : Finset V) ⊆ Aᶜ from
      insert_subset hw (singleton_subset_iff.mpr hu))
    rw [sum_pair a.ne] at q
    have := lists w u
    rw [one w hw,one u hu] at this
    exact card_pos.mp (by omega)
  have pay {w u : V} (he : s(w,u) ∈ inside H Aᶜ) : 4 ≤ f w + f u := by
    obtain ⟨i,hi',ne⟩ := exists_mem_ne cnt s(w,u)
    obtain ⟨z,hz⟩ := pos i hi'
    obtain ⟨G,_,t⟩ := step H Aᶜ i hi' z hz
    have ss : choices H Aᶜᶜ s(w,u) ⊆ {z} := by
      intro v hv
      apply mem_singleton.mpr
      by_contra h
      have hh : s(w,u) ∈ inside G Aᶜ := by rw [t.erase]; exact mem_erase.mpr ⟨ne.symm,he⟩
      exact blocked G Aᶜ (by have := t.pack; omega) _ hh v (mem_filter.mp hv).1
        (t.keep _ _ hv hh h)
    have := card_le_card ss
    rw [card_singleton] at this
    obtain ⟨_,hw,hu⟩ := (ins H Aᶜ _ _).mp he
    have := lists w u
    rw [one w hw,one u hu] at this
    omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inside H Aᶜ).card by omega)
  induction e using Sym2.ind with
  | h w u =>
  obtain ⟨a,hw,hu⟩ := (ins H Aᶜ _ _).mp he
  obtain ⟨b,c,hbc,hc⟩ := outside H Aᶜ {w,u} card_le_two cnt
  obtain ⟨_,hb,hc'⟩ := (ins H Aᶜ _ _).mp hbc
  have q := sum_le_sum_of_subset (f := f) (show ({c,w,u} : Finset V) ⊆ Aᶜ from
      insert_subset hc' (insert_subset hw (singleton_subset_iff.mpr hu)))
  rw [sum_insert hc,sum_pair a.ne] at q
  have := pay he
  have := pay hbc
  have := one b hb
  have := hi b hb
  omega

private lemma shortCut (A : Finset V) (hm : Best H A)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (hn : 11 ≤ Fintype.card V)
    (lb : 5 ≤ (monoEdges H A).card) (ub : (monoEdges H A).card ≤ 6)
    (gap : r H A + 5 ≤ Fintype.card V) : SatisfiesDBTL H := by
  by_contra no
  have bad := fail H A no
  have pb := part H A
  have := hm.2.1
  have low : trianglePackingNumber H ≤ 2 := by omega
  have band : RangeOK (Fintype.card V) (monoEdges H A).card 2 := by unfold RangeOK; omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨G,dec,s,U,c,bd,sub,uc,_,used,cap,base,alt⟩ :=
    first H A hm.1 _ (enough H A hm dense 2 band low) (by omega)
  have := c.pack
  have := c.count
  have sz := size A
  have par := fun i => parabola _ _ _ _ _ _ i sz (total H A) dense
  have a := par 1
  have b := par 3
  have b5 := par 5
  have eu : (inside G A).card ≤ 3 := by omega
  have eq := c.budget
  rcases alt with ⟨thin,ex⟩|thick
  · have l : Aᶜ.card ≤ r H A := by omega
    have y : 4 ≤ Aᶜ.card := by omega
    have r2 : r H A ≤ Aᶜ.card+2 := by omega
    have cnt : 2 ≤ (inside H Aᶜ).card := by
      interval_cases (inside G A).card <;> omega
    by_cases two : s = 2
    · rw [two] at c uc
      exact mixed H A U low y (by omega) cnt (by omega) (by omega) used G c cap base
    have ee : (inside G A).card = 2 := by
      interval_cases (inside G A).card <;> omega
    have up (v) (hv : v ∈ Aᶜ) : g G A v ≤ 4 := by
      have q := ex (by omega) v hv
      rw [ee] at q
      rw [cap v hv]; split <;> omega
    exact forced G A (by rw [ee] at thin; omega) (by rw [c.other]; exact cnt)
      (by omega) (by omega) (fun v hv => by have := base v hv; split_ifs at this <;> omega) up
  obtain ⟨J,d,t,u,v⟩ := free G Aᶜ
  have pk := u.pack
  have t1 := u.count
  rw [c.other] at t1
  have w := u.budget
  rw [swapR,swapR,c.budget] at w
  let f (i : V) := g J A i - 2
  have q := nonemptyBound J A v f (by intros; unfold f; omega) (by omega)
  have eq' : (∑ i ∈ Aᶜ, f i) + 2*Aᶜ.card = r J A := by
    rw [mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_congr rfl fun i h => Nat.sub_add_cancel ((thick i h).trans (inc G u.le A i))
  omega

/-- A strictly dense graph on `11` vertices satisfies DBTL when `b ≤ 4`. The proof is the
--criterion `dbtl_of_global_phase`, so this adds no coverage over it; it only states the
--bound on `b` without a cut condition. -/
theorem dbtl_of_card_eq_eleven_tau_bip_le (hn : Fintype.card V = 11)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, (monoEdges H A).card ≤ 4) : SatisfiesDBTL H := by
  obtain ⟨A,h⟩ := w
  apply dbtl_of_global_phase H dense
  refine ⟨A,?_⟩
  unfold Phase target
  rw [hn] at dense ⊢
  norm_num [Nat.choose_two_right] at dense ⊢
  omega

/-- A strictly dense graph on `n ≥ 11` vertices with `m` edges satisfies DBTL when `b ≤ 6` and
--`⌊n²/4⌋ + b + 5 ≤ m + n` (`n² / 4` is natural-number division, so the floor). The graph must
--have at least five edges more than a complete bipartite graph plus the deletions `b`. -/
theorem dbtl_of_tau_bip_le_six_margin (hn : 11 ≤ Fintype.card V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, (monoEdges H A).card ≤ 6 ∧
      (Fintype.card V)^2/4 + (monoEdges H A).card + 5 ≤ H.edgeFinset.card + Fintype.card V) :
    SatisfiesDBTL H := by
  obtain ⟨B,hb,mar⟩ := w
  obtain ⟨A,h⟩ := bestCut H
  have := h.1 B
  by_cases sm : (monoEdges H A).card ≤ 4
  · by_cases eq : Fintype.card V = 11
    · exact dbtl_of_card_eq_eleven_tau_bip_le H eq dense ⟨A,sm⟩
    exact dbtl_of_n_ge_three_tau_bip H dense ⟨A,by omega⟩
  have bound : 4*(A.card*Aᶜ.card) ≤ (Fintype.card V)^2 := by
    nlinarith only [congrArg (· ^2) (size A),sq_nonneg ((A.card:ℤ)-Aᶜ.card)]
  have := total H A
  exact shortCut H A h dense hn (by omega) (by omega) (by omega)

/-- A strictly dense graph on `n ≥ 13` vertices satisfies DBTL when `b ≤ 6`. Strict density
--implies the margin of `dbtl_of_tau_bip_le_six_margin` for `n ≥ 13`, so this is a special
--case of that theorem. -/
theorem dbtl_of_card_ge_thirteen_tau_bip_le_six (hn : 13 ≤ Fintype.card V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, (monoEdges H A).card ≤ 6) : SatisfiesDBTL H := by
  obtain ⟨A,h⟩ := w
  apply dbtl_of_tau_bip_le_six_margin H (by omega) dense
  refine ⟨A,h,?_⟩
  have := twice (Fintype.card V)
  omega

private lemma smallRoom (n m b x y r : ℕ) (sz : x+y=n)
    (cnt : r+m=x*y+b) (dense : n.choose 2 < 2*m) (hn : 14 ≤ n)
    (lo : 7 ≤ b) (hi : 2*b ≤ n)
    (extra : (n = 14 → 49 ≤ m) ∧ (n = 15 → 55 ≤ m) ∧
      (n = 16 → 62 ≤ m) ∧ (n = 18 → 78 ≤ m)) :
    19 ≤ n ∨ (b = 7 ∧ r+7 ≤ n) ∨ (b = 8 ∧ r+6 ≤ n) ∨
      (b = 9 ∧ r+6 ≤ n ∧ r+y ≤ 21) := by
  apply or_iff_not_imp_left.mpr
  intro small
  have a : 4*(x*y) ≤ n^2 := by
    linarith only [sq_nonneg ((x:ℤ)-y),congrArg (· ^2) sz]
  have c : 4*(x*y)+4*y ≤ n^2+2*n+1 := by
    linarith only [sq_nonneg ((x:ℤ)-y+1),congrArg (· ^2) sz,sz]
  have tn := twice n
  have : n ≤ 18 := by omega
  interval_cases n <;> norm_num at a c tn ⊢ <;> omega

/-- A strictly dense graph on `n ≥ 11` vertices with `2b ≤ n` satisfies DBTL, except at six
--edge floors, given as lower bounds on the number of edges: `29` at `n = 11`, `35` at `n = 12`,
--`49` at `n = 14`, `55` at `n = 15`, `62` at `n = 16` and `78` at `n = 18`. Strict density forces
--`m ≥ 28, 34, 46, 53, 61, 77` at these orders, so the exceptions are exactly the pairs
--`(n, m) = (11, 28), (12, 34), (14, 46..48), (15, 53..54), (16, 61), (18, 77)`. There is no
--exception at `n = 13`, `n = 17` or any `n ≥ 19`. -/
theorem dbtl_of_n_ge_two_tau_bip_margin (hn : 11 ≤ Fintype.card V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 2*(monoEdges H A).card ≤ Fintype.card V)
    (extra : (Fintype.card V = 11 → 29 ≤ H.edgeFinset.card) ∧
      (Fintype.card V = 12 → 35 ≤ H.edgeFinset.card) ∧
      (Fintype.card V = 14 → 49 ≤ H.edgeFinset.card) ∧
      (Fintype.card V = 15 → 55 ≤ H.edgeFinset.card) ∧
      (Fintype.card V = 16 → 62 ≤ H.edgeFinset.card) ∧
      (Fintype.card V = 18 → 78 ≤ H.edgeFinset.card)) :
    SatisfiesDBTL H := by
  obtain ⟨B,hb⟩ := w
  obtain ⟨A,h⟩ := bestCut H
  have := h.1 B
  by_cases sm : (monoEdges H A).card ≤ 6
  · by_cases big : 13 ≤ Fintype.card V
    · exact dbtl_of_card_ge_thirteen_tau_bip_le_six H big dense ⟨A,sm⟩
    apply dbtl_of_tau_bip_le_six_margin H hn dense
    refine ⟨A,sm,?_⟩
    have top : Fintype.card V ≤ 12 := by omega
    interval_cases Fintype.card V <;> norm_num at * <;> omega
  by_cases small : 18*(monoEdges H A).card < 7*Fintype.card V
  · exact dbtl_of_seven_n_gt_eighteen_tau_bip H (by omega) dense ⟨A,small⟩
  have room := smallRoom _ _ _ _ _ _ (size A) (total H A) dense (by omega)
    (by omega) (by omega) extra.2.2
  exact joint H A h dense (((monoEdges H A).card-1)/2) (by unfold RangeOK; omega)
    (by omega) room (by omega) (by omega)

/- The first stage may leave 3b/14 requests. Charge the saturated columns separately. -/
private lemma front (a l b w h c z D L : ℚ) (dd : a-h ≤ D) (dp : 0 ≤ D) (ll : a-l ≤ L) (az : 0 ≤ a) (lz : 0 ≤ l) (hz : 0 ≤ h)
    (pos : 0 < z) (bp : 0 < b) (sq : b ≤ z^2)
    (wd : 99*z ≤ 10*w) (cap : 9*z ≤ 11*c) (cost : h*c ≤ b)
    (lo : (w-h)*l + D*L + h*c ≤ 5*b/2)
    (high : (a-h)*a ≤ 5*b/2) (base : (w-h)*l ≤ 5*b/2) : 14*(l*a) ≤ 3*b := by
  by_contra! no
  have hh : 3*h ≤ 4*z := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [mul_le_mul_of_nonneg_left cap hz,cost,sq,sq_nonneg z]
  have al : l ≤ a := by
    by_contra! bad
    have low : 8*z*l ≤ 5*b/2 := by
      linarith only [base,mul_le_mul_of_nonneg_right (show 8*z ≤ w-h by linarith) lz]
    have sm : l ≤ z/2 := by
      apply le_of_mul_le_mul_left _ pos
      linarith only [low,sq,sq_nonneg z]
    linarith only [no,low,mul_le_mul_of_nonneg_left (bad.le.trans sm) lz,bp]
  have lo : (w-h)*l + (a-h)*(a-l) + h*c ≤ 5*b/2 := by
    linarith only [lo,mul_le_mul dd ll (sub_nonneg.mpr al) dp]
  have aw : a < w := by
    by_contra! big
    linarith only [high,sq,mul_le_mul (show 8*z ≤ a-h by linarith)
      (show 9*z ≤ a by linarith) (by positivity) (by linarith),show 0 < z^2 by positivity]
  have step : 14*a^3 ≤ (38*a-3*w)*b+14*a*h*(a-c) := by
    linarith only [mul_le_mul_of_nonneg_right lo az,
      mul_le_mul_of_nonneg_right no.le (sub_nonneg.mpr aw.le)]
  have ac : c ≤ a := by
    by_contra! bad
    have weak : 14*a^3 ≤ (38*a-3*w)*b := by
      linarith only [step,mul_le_mul_of_nonneg_left bad.le (mul_nonneg az hz)]
    have up := weak.trans (mul_le_mul_of_nonneg_left sq
      (nonneg_of_mul_nonneg_left (le_trans (by positivity) weak) bp))
    have := mul_nonneg (sq_nonneg (25*a-24*z)) (show 0 ≤ 25*a+48*z by positivity)
    linarith only [this,up,mul_le_mul_of_nonneg_right wd (sq_nonneg z),
      show 0 < z^3 by positivity,show 0 ≤ a*z^2 by positivity]
  have poly : 126*a^3*z ≤ (216*a*z-27*w*z+154*a^2)*b := by
    have eq := mul_le_mul_of_nonneg_right cost (mul_nonneg az (sub_nonneg.mpr ac))
    have non := mul_nonneg (mul_nonneg az hz) (sub_nonneg.mpr ac)
    linarith only [mul_le_mul_of_nonneg_right step pos.le,
      mul_le_mul_of_nonneg_right cap non,eq,mul_le_mul_of_nonneg_right cap (mul_nonneg az bp.le)]
  have up : 126*a^3*z ≤ (216*a*z-27*w*z+154*a^2)*z^2 := by
    apply poly.trans
    exact mul_le_mul_of_nonneg_left sq (nonneg_of_mul_nonneg_left
      (le_trans (by positivity) poly) bp)
  have := mul_nonneg (sq_nonneg (1000*a-1267*z)) (mul_nonneg (show 0 ≤ 4500*a+5903*z by positivity) pos.le)
  linarith only [this,up,mul_le_mul_of_nonneg_right wd (show 0 ≤ z^3 by positivity),
    show 0 < z^4 by positivity,show 0 ≤ a*z^3 by positivity]

/- The second stage may leave 2b/7 requests. Its width is at least half the order. -/
private lemma back (a l b w d z D L : ℚ) (dd : a-d ≤ D) (ll : a-l ≤ L) (lp : 0 ≤ L) (az : 0 ≤ a) (lz : 0 ≤ l)
    (pos : 0 < z) (bp : 0 < b) (sq : b ≤ z^2)
    (dz : 0 ≤ d) (wd : 10*z ≤ w) (cap : d ≤ z)
    (lo : w*l + D*L ≤ 5*b/2)
    (high : (a-d)*a ≤ 5*b/2) (base : w*l ≤ 5*b/2) : 7*(l*a) ≤ 2*b := by
  by_contra! no
  have large : z < a := by
    by_contra! bad
    linarith only [no,base,bp,mul_le_mul_of_nonneg_right wd lz,
      mul_le_mul_of_nonneg_right bad lz]
  have aw : a < w := by
    by_contra! big
    linarith only [high,sq,mul_le_mul (show 9*z ≤ a-d by linarith)
      (show 10*z ≤ a by linarith) (by positivity) (by linarith),show 0 < z^2 by positivity]
  have lo : w*l + (a-d)*(a-l) ≤ 5*b/2 := by
    linarith only [lo,mul_le_mul_of_nonneg_right dd lp,
      mul_le_mul_of_nonneg_left ll (show 0 ≤ a-d by linarith)]
  have step : 14*a^3-14*d*a^2 ≤ (39*a-4*w-4*d)*b := by
    linarith only [mul_le_mul_of_nonneg_right lo az,
      mul_le_mul_of_nonneg_right no.le (show 0 ≤ w-a+d by linarith)]
  have up : 14*a^3-14*d*a^2 ≤ (39*a-4*w-4*d)*z^2 := by
    apply step.trans
    exact mul_le_mul_of_nonneg_left sq (nonneg_of_mul_nonneg_left
      (le_trans (by linarith only [mul_nonneg (show 0 ≤ a-d by linarith) (sq_nonneg a)]) step) bp)
  have := mul_nonneg (sq_nonneg (1000*a-1353*z)) (show 0 ≤ 500*a+853*z by positivity)
  linarith only [this,up,mul_le_mul_of_nonneg_right wd (sq_nonneg z),
    mul_le_mul_of_nonneg_right cap (show 0 ≤ 14*a^2-4*z^2 by nlinarith),
    show 0 < z^3 by positivity,show 0 ≤ a*z^2 by positivity]

private lemma frontNat (a l b h c n : ℕ) (nn : 200 < n) (sq : 400*b ≤ n^2)
    (bp : 0 < b) (cap : 9*n ≤ 220*c)
    (cost : h*c ≤ b)
    (lo : 99*n*l+200*((a-h)*(a-l)+h*c) ≤ 500*b+200*h*l)
    (hi : 2*((a-h)*a) ≤ 5*b) : 14*(l*a) ≤ 3*b := by
  have hh : (a:ℚ)-h ≤ ↑(a-h) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show a ≤ a-h+h by omega)
  have hl : (a:ℚ)-l ≤ ↑(a-l) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show a ≤ a-l+l by omega)
  have u : 99*(n:ℚ)*l+200*(↑(a-h)*↑(a-l)+h*c) ≤ 500*b+200*h*l := by exact_mod_cast lo
  have v : 2*((↑(a-h):ℚ)*a) ≤ 5*b := by exact_mod_cast hi
  have t := front a l b (99*n/200) h c (n/20 : ℚ) (a-h : ℕ) (a-l : ℕ) hh (by positivity) hl
    (by positivity) (by positivity) (by positivity) (by have : 0 < n := (by omega); positivity)
    (by positivity) (by linarith only [show 400*(b:ℚ) ≤ (n:ℚ)^2 by exact_mod_cast sq])
    (by linarith only)
    (by linarith only [show 9*(n:ℚ) ≤ 220*c by exact_mod_cast cap])
    (by exact_mod_cast cost) (by linarith only [u])
    (by linarith only [v,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℚ) a)])
    (by linarith only [u,show (0:ℚ) ≤ ↑(a-h : ℕ)*↑(a-l : ℕ) by positivity,
      show (0:ℚ) ≤ h*c by positivity])
  exact_mod_cast t

private lemma backNat (a l b w d n : ℕ) (nn : 200 < n) (sq : 400*b ≤ n^2)
    (bp : 0 < b) (wd : n ≤ 2*w) (cap : 20*d ≤ n)
    (lo : 2*(w*l+(a-d)*(a-l)) ≤ 5*b)
    (hi : 2*((a-d)*a) ≤ 5*b) : 7*(l*a) ≤ 2*b := by
  have hh : (a:ℚ)-d ≤ ↑(a-d) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show a ≤ a-d+d by omega)
  have hl : (a:ℚ)-l ≤ ↑(a-l) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (show a ≤ a-l+l by omega)
  have u : 2*((w:ℚ)*l+↑(a-d)*↑(a-l)) ≤ 5*b := by exact_mod_cast lo
  have v : 2*((↑(a-d):ℚ)*a) ≤ 5*b := by exact_mod_cast hi
  have t := back a l b w d (n/20 : ℚ) (a-d : ℕ) (a-l : ℕ) hh hl
    (by positivity) (by positivity) (by positivity) (by have : 0 < n := (by omega); positivity)
    (by positivity) (by linarith only [show 400*(b:ℚ) ≤ (n:ℚ)^2 by exact_mod_cast sq])
    (by positivity) (by linarith only [show (n:ℚ) ≤ 2*w by exact_mod_cast wd])
    (by linarith only [show 20*(d:ℚ) ≤ n by exact_mod_cast cap])
    (by linarith only [u]) (by linarith only [v,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℚ) a)])
    (by linarith only [u,show (0:ℚ) ≤ ↑(a-d : ℕ)*↑(a-l : ℕ) by positivity])
  exact_mod_cast t

private lemma squareData (n m b x y r : ℕ) (size : x+y=n)
    (cnt : r+m=x*y+b) (dense : n.choose 2 < 2*m)
    (big : n < 2*b) (sq : 400*b ≤ n^2) :
    200 < n ∧ 7*n ≤ 16*y ∧ 2*r ≤ 3*b := by
  have nn : 200 < n := by
    by_contra! h
    nlinarith only [big,h,sq]
  have d : 4*r + x^2+y^2 ≤ 6*b+2*x*y := by
    linarith only [cnt,dense,twice n,big,congrArg (· ^2) size]
  have dif : 8*x ≤ 8*y+n := by
    by_contra! bad
    nlinarith only [bad,d,Nat.zero_le r,sq]
  exact ⟨nn,by omega,by linarith only [d,sq_nonneg ((x:ℤ)-y)]⟩

private lemma firstBound (A : Finset V) {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (st : Stage H A G s) (hm : Minimum H A)
    (b n d : ℕ) (nn : 200 < n) (sq : 400*b ≤ n^2) (bp : 0 < b)
    (wd : 7*n ≤ 16*Aᶜ.card) (dd : d = n/20)
    (par : ∀ l, 4*r H A+2*l*n ≤ 4*l*Aᶜ.card+6*b+l*l)
    (bud : 2*r H A ≤ 3*b) (sb : 2*s < b)
    (bl : Block G A (Aᶜ.filter fun v => g G A v + 2 ≤ g H A v+d)) :
    14*(inside G A).card ≤ 3*b := by
  let C := Aᶜ.filter fun v => g G A v + 2 ≤ g H A v+d
  have sub : C ⊆ Aᶜ := filter_subset _ _
  let h := Aᶜ.card-C.card
  have hc : h+C.card = Aᶜ.card := Nat.sub_add_cancel (card_le_card sub)
  have pay : h*(d-1) + ∑ v ∈ Aᶜ \ C, g H A v ≤ ∑ v ∈ Aᶜ \ C, g G A v := by
    unfold h
    rw [← card_sdiff_of_subset sub,← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have := mem_sdiff.mp hi
    have : ¬ g G A i + 2 ≤ g H A i+d := fun t => this.2 (mem_filter.mpr ⟨this.1,t⟩)
    omega
  have cost : h*(d-1) ≤ b := by
    have := sum_le_sum (s := C) fun v _ => inc H st.le A v
    have := sum_sdiff (f := g H A) sub
    have := sum_sdiff (f := g G A) sub
    have eq := st.budget
    unfold r at eq
    omega
  have cap : 9*n ≤ 220*(d-1) := by omega
  have pos : C.Nonempty := by
    apply card_pos.mp
    by_contra! no
    have hh : n ≤ 3*h := by omega
    nlinarith only [Nat.mul_le_mul hh cap,cost,sq,nn]
  by_cases k : 0 < (inside G A).card
  · obtain ⟨l,a,_,ka,lo,hi⟩ := loss G A C sub pos 0
      (st.preserve 0 (slack0 H A hm)) bl k
    simp only [Nat.sub_zero] at lo hi
    have eq := st.budget
    have bound : C.card*l+(a-h)*(a-l)+h*(d-1) ≤ r G A := by
      have := sum_sdiff (f := g G A) sub
      unfold h at pay ⊢
      unfold r
      omega
    have width : 7*n ≤ 20*C.card := by
      by_contra! no
      have hh : n ≤ 12*h := by omega
      nlinarith only [Nat.mul_le_mul hh cap,cost,sq,nn]
    have sm : 50*l ≤ n := by
      by_contra! no
      have mul := Nat.mul_le_mul width no.le
      nlinarith only [eq,bud,sb,bound,sq,mul,nn,Nat.zero_le ((a-h)*(a-l)),Nat.zero_le (h*(d-1))]
    refine (Nat.mul_le_mul_left 14 ka).trans (frontNat a l b h (d-1) n nn sq bp
      cap cost ?_ (by unfold h; omega))
    linarith only [eq,par l,sb,bound,congrArg (· * l) hc,Nat.mul_le_mul_right l sm]
  omega

private lemma squareCut (A : Finset V) (hm : Minimum H A)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (big : Fintype.card V < 2*(monoEdges H A).card)
    (sq : 400*(monoEdges H A).card ≤ (Fintype.card V)^2)
    (wide : Aᶜ.card ≤ A.card) : SatisfiesDBTL H := by
  by_contra no
  let b := (monoEdges H A).card
  let n := Fintype.card V
  have bad : 2*trianglePackingNumber H < b := fail H A no
  obtain ⟨nn,wd,rr⟩ := squareData n _ b _ _ _ (size A) (total H A) dense big sq
  let d := n/20
  obtain ⟨G,dec,s,c,cap,bl⟩ := greedy H A (fun v => g H A v+d) (by intros; omega)
  obtain ⟨J,inst,t,u,v⟩ := free G Aᶜ
  have := c.pack
  have := u.pack
  have := c.budget
  have := u.budget
  rw [swapR G] at this
  have par (l : ℕ) : 4*r H A+2*l*n ≤ 4*l*Aᶜ.card+6*b+l*l := by
    have q := parabola _ _ _ _ _ _ l (size A) (total H A) dense
    unfold b n
    omega
  have x := firstBound H A c hm b n d nn sq (by omega) wd rfl par rr (by omega) bl
  have sz : A.card+Aᶜ.card=n := size A
  have y : 7*(inside J Aᶜ).card ≤ 2*b := by
    by_cases k : 0 < (inside J Aᶜ).card
    · have st := u.preserve (fun _ => d) (debit H c (slack0 H Aᶜ (flipMin H A hm)) cap)
      obtain ⟨l,a,_,ka,lo,hi⟩ := loss J Aᶜ Aᶜᶜ (Subset.refl _) (card_pos.mp (by rw [compl_compl]; omega)) d st v k
      simp only [Nat.sub_self,Nat.sub_zero] at lo hi
      change _ ≤ r J Aᶜ at lo
      exact (Nat.mul_le_mul_left 7 ka).trans (backNat a l b Aᶜᶜ.card d n nn sq (by omega)
        (by rw [compl_compl]; omega) (by unfold d; omega) (by omega) (by omega))
    omega
  have t1 := u.count
  rw [c.other] at t1
  have := c.count
  have pb : (inside H A).card + (inside H Aᶜ).card = b := part H A
  omega

/-- A strictly dense graph satisfies DBTL when `400b ≤ n²`, where `b` is its bipartite deletion
--number. The constant replaces the `3600` of `dbtl_of_sq_ge_3600_tau_bip` in the same two-stage
--greedy framework; this is a sharpening of constants, not a new method. Beyond the linear
--criteria the condition first adds coverage at `n = 201`. It settles no whole order `n ≥ 12`. -/
theorem dbtl_of_sq_ge_400_tau_bip
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 400*(monoEdges H A).card ≤ (Fintype.card V)^2) : SatisfiesDBTL H := by
  obtain ⟨B,hb⟩ := w
  obtain ⟨A,hm⟩ := minimum H
  have sq := (Nat.mul_le_mul_left 400 (hm B)).trans hb
  by_cases small : 3*(monoEdges H A).card ≤ Fintype.card V
  · exact dbtl_of_n_ge_three_tau_bip H dense ⟨A,small⟩
  by_cases lin : 2*(monoEdges H A).card ≤ Fintype.card V
  · apply dbtl_of_n_ge_two_tau_bip_ge_75 H _ dense ⟨A,lin⟩
    by_contra! bad
    nlinarith only [sq,bad,lt_of_not_ge small]
  rcases le_total Aᶜ.card A.card with h|h
  · exact squareCut H A hm dense (lt_of_not_ge lin) sq h
  exact squareCut H Aᶜ (flipMin H A hm) dense (by rw [flip]; omega)
    (by rw [flip]; exact sq) (by rwa [compl_compl])

private lemma completeCross (A : Finset V) :
    (cutEdges ⊤ A).card = A.card*Aᶜ.card := by
  have h := cross ⊤ A
  have z : ∀ v ∈ Aᶜ, (miss ⊤ A v).card = 0 := by
    intro v hv
    apply card_eq_zero.mpr
    ext x
    simp [miss]
    have := mem_compl.mp hv
    grind
  rwa [sum_eq_zero z,zero_add] at h

private lemma balanced (A : Finset V) (a : A.card = Fintype.card V / 2) :
    (cutEdges ⊤ A).card = (Fintype.card V)^2/4 := by
  rw [completeCross,card_compl,a]
  generalize Fintype.card V = n
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · rw [show n-n/2 = n/2 by omega]
    have : n^2 = 4*(n/2*(n/2)) := by nlinarith
    omega
  rw [show n-n/2 = n/2+1 by omega]
  have : n^2 = 4*(n/2*(n/2+1))+1 := by nlinarith
  omega

omit [DecidableEq V] in
private lemma edgeMem (a b : V) : s(a,b) ∈ H.edgeFinset ↔ H.Adj a b :=
  mem_edgeFinset.trans (mem_edgeSet H)

private lemma cutSub (A : Finset V) : cutEdges H A ⊆ H.edgeFinset := filter_subset _ _

private lemma keep (A : Finset V) (sub : cutEdges ⊤ A ⊆ H.edgeFinset) :
    cutEdges ⊤ A ⊆ cutEdges H A :=
  fun _ h => mem_filter.mpr ⟨sub h,(mem_filter.mp h).2⟩

private lemma realize (S : Finset (Sym2 V)) (hs : S ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.edgeFinset = S := by
  classical
  refine ⟨fromEdgeSet S, inferInstance, ?_⟩
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeMem,fromEdgeSet_adj]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_edgeFinset.mp (hs h)⟩⟩

private lemma witness (n b : ℕ) (cap : n^2/4+b ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = n^2/4+b ∧ (monoEdges G A).card = b ∧ Minimum G A := by
  obtain ⟨A,_,a⟩ := exists_subset_card_eq
    (show n/2 ≤ (univ : Finset (Fin n)).card by simp; omega)
  have h : (cutEdges ⊤ A).card = n^2/4 := by
    rw [balanced A (by simp [a]), Fintype.card_fin]
  obtain ⟨S,sub,ss,c⟩ := exists_subsuperset_card_eq
    (show cutEdges ⊤ A ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset from cutSub ⊤ A)
    (show (cutEdges ⊤ A).card ≤ n^2/4+b by omega)
    (by rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]; exact cap)
  obtain ⟨G,dec,eq⟩ := realize S ss
  have m : G.edgeFinset.card = n^2/4+b := by rw [eq,c]
  have low : n^2/4 ≤ (cutEdges G A).card := by
    rw [← h]
    apply card_le_card
    exact keep G A (by rw [eq]; exact sub)
  have ub (B : Finset (Fin n)) : b ≤ (monoEdges G B).card := by
    have s := size B
    rw [Fintype.card_fin] at s
    have cap' : 4*(B.card*Bᶜ.card) ≤ n^2 := by
      nlinarith only [congrArg (· ^2) s,sq_nonneg ((B.card:ℤ)-Bᶜ.card)]
    have := total G B
    omega
  have z := cost G A
  have q : (monoEdges G A).card = b := by have := ub A; omega
  exact ⟨G,dec,A,m,q,fun B => q.le.trans (ub B)⟩

/-- Conditional split-graph reduction using `n ≥ 19` and `2b ≤ n`. The clique part `K` has at
--least `19` vertices, and `rest` must supply DBTL for every strictly dense graph on `↥K` that
--fails the bound. This is not an unconditional split-graph theorem. -/
theorem split_graph_tuza_of_n_ge_two_tau_bip_ge_19 (K : Finset V)
    (hn : 19 ≤ K.card) (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, 2*(monoEdges G A).card ≤ K.card) →
      SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, 2*(monoEdges G A).card ≤ K.card
  · exact dbtl_of_n_ge_two_tau_bip_ge_19 G (by simpa using hn) d (by simpa using h)
  exact rest G dense h

/-- Conditional split-graph reduction using `400b ≤ n²` at any order of the clique part `K`.
--`rest` must supply DBTL for every strictly dense graph on `↥K` that fails the bound. This is
--not an unconditional split-graph theorem. -/
theorem split_graph_tuza_of_sq_ge_400_tau_bip (K : Finset V)
    (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, 400*(monoEdges G A).card ≤ K.card^2) →
      SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, 400*(monoEdges G A).card ≤ K.card^2
  · exact dbtl_of_sq_ge_400_tau_bip G d (by simpa using h)
  exact rest G dense h

/-- Conditional split-graph reduction using `2b ≤ n` for `|K| ≥ 11` outside the six edge
--floors. `rest` must supply DBTL for every strictly dense graph on `↥K` that either fails
--`2b ≤ |K|` or has exactly `28` edges at `|K| = 11`, `34` at `|K| = 12`, at most `48` at
--`|K| = 14`, at most `54` at `|K| = 15`, `61` at `|K| = 16` or `77` at `|K| = 18`. This is not
--an unconditional split-graph theorem. -/
theorem split_graph_tuza_of_n_ge_two_tau_bip_margin (K : Finset V)
    (hn : 11 ≤ K.card) (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card →
      (¬ (∃ A, 2*(monoEdges G A).card ≤ K.card) ∨
        (K.card = 11 ∧ G.edgeFinset.card = 28) ∨ (K.card = 12 ∧ G.edgeFinset.card = 34) ∨
        (K.card = 14 ∧ G.edgeFinset.card ≤ 48) ∨ (K.card = 15 ∧ G.edgeFinset.card ≤ 54) ∨
        (K.card = 16 ∧ G.edgeFinset.card = 61) ∨ (K.card = 18 ∧ G.edgeFinset.card = 77)) →
      SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  by_contra no
  have rem := mt (rest G dense) no
  push Not at rem
  apply no
  apply dbtl_of_n_ge_two_tau_bip_margin G (by simpa using hn) (by simpa using dense)
    (by simpa using rem.1)
  rw [Fintype.card_coe]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro eq <;> rw [eq] at dense <;>
    norm_num [Nat.choose_two_right] at dense <;> omega

/-- Witness for the order-eleven criterion: `11` vertices, `34` edges, `b = 4`, strictly dense and
--below `7n²/16`. It fails the earlier bound `3b ≤ n` and meets `2b ≤ n`. Like all six witnesses
--it is a complete bipartite graph plus `b` internal edges, so it has no missing crossing pair
--and already satisfies the earlier `Phase` criterion: it separates the numerical hypotheses
--of this module, not the earlier criteria. -/
theorem witness_11 :
    ∃ G : SimpleGraph (Fin 11), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 34 ∧ (monoEdges G A).card = 4 ∧ Minimum G A ∧
      Nat.choose 11 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*11^2 ∧
      11 < 3*(monoEdges G A).card ∧ 2*(monoEdges G A).card ≤ 11 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 11 4 (by rw [Nat.choose_two_right]; decide)
  have d : Nat.choose 11 2 < 2*G.edgeFinset.card := by rw [Nat.choose_two_right,m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,
    by rw [b]; decide,?_⟩
  exact dbtl_of_card_eq_eleven_tau_bip_le G (Fintype.card_fin _) (by rw [Fintype.card_fin]; exact d)
    ⟨A,b.le⟩

/-- Witness for the margin criterion with `b ≤ 6`: `11` vertices, `36` edges, `b = 6`. It fails the
--earlier linear bound `18b < 7n` and meets the margin. It has no missing crossing pair and
--already satisfies the earlier `Phase` criterion. -/
theorem witness_11_b6 :
    ∃ G : SimpleGraph (Fin 11), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 36 ∧ (monoEdges G A).card = 6 ∧ Minimum G A ∧
      Nat.choose 11 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*11^2 ∧
      7*11 ≤ 18*(monoEdges G A).card ∧ 11^2/4 + (monoEdges G A).card + 5 ≤ G.edgeFinset.card + 11 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 11 6 (by rw [Nat.choose_two_right]; decide)
  have d : Nat.choose 11 2 < 2*G.edgeFinset.card := by rw [Nat.choose_two_right,m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,
    by rw [m,b]; decide,?_⟩
  exact dbtl_of_tau_bip_le_six_margin G (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]; exact d)
    ⟨A,b.le,by rw [m,b,Fintype.card_fin]; decide⟩

/-- Witness for the margin criterion at order twelve: `12` vertices, `42` edges, `b = 6`. It fails
--the earlier bounds `18b < 7n` and `b ≤ 5` at `n = 12`. It has no missing crossing pair and
--already satisfies the earlier `Phase` criterion. -/
theorem witness_12_b6 :
    ∃ G : SimpleGraph (Fin 12), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 42 ∧ (monoEdges G A).card = 6 ∧ Minimum G A ∧
      Nat.choose 12 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*12^2 ∧
      7*12 ≤ 18*(monoEdges G A).card ∧ 12^2/4 + (monoEdges G A).card + 5 ≤ G.edgeFinset.card + 12 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 12 6 (by rw [Nat.choose_two_right]; decide)
  have d : Nat.choose 12 2 < 2*G.edgeFinset.card := by rw [Nat.choose_two_right,m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,
    by rw [m,b]; decide,?_⟩
  exact dbtl_of_tau_bip_le_six_margin G (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin]; exact d)
    ⟨A,b.le,by rw [m,b,Fintype.card_fin]; decide⟩

/-- Witness for the criterion `n ≥ 13`, `b ≤ 6`: `13` vertices, `48` edges, `b = 6`. It fails the
--earlier linear bound `18b < 7n` and meets `2b ≤ n`. It has no missing crossing pair and already
--satisfies the earlier `Phase` criterion. -/
theorem witness_13 :
    ∃ G : SimpleGraph (Fin 13), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 48 ∧ (monoEdges G A).card = 6 ∧ Minimum G A ∧
      Nat.choose 13 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*13^2 ∧
      7*13 ≤ 18*(monoEdges G A).card ∧ 2*(monoEdges G A).card ≤ 13 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 13 6 (by rw [Nat.choose_two_right]; decide)
  have d : Nat.choose 13 2 < 2*G.edgeFinset.card := by rw [Nat.choose_two_right,m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,
    by rw [b]; decide,?_⟩
  exact dbtl_of_card_ge_thirteen_tau_bip_le_six G (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]; exact d)
    ⟨A,b.le⟩

/-- Witness for the linear criterion from order nineteen: `20` vertices, `110` edges, `b = 10`. It
--fails the earlier linear bound `18b < 7n` and meets `2b ≤ n`. It has no missing crossing pair
--and already satisfies the earlier `Phase` criterion. -/
theorem witness_20 :
    ∃ G : SimpleGraph (Fin 20), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 110 ∧ (monoEdges G A).card = 10 ∧ Minimum G A ∧
      Nat.choose 20 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*20^2 ∧
      7*20 ≤ 18*(monoEdges G A).card ∧ 2*(monoEdges G A).card ≤ 20 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 20 10 (by rw [Nat.choose_two_right]; decide)
  have d : Nat.choose 20 2 < 2*G.edgeFinset.card := by rw [Nat.choose_two_right,m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,
    by rw [b],?_⟩
  exact dbtl_of_n_ge_two_tau_bip_ge_19 G (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin]; exact d)
    ⟨A,by rw [b,Fintype.card_fin]⟩

/-- Witness for the quadratic criterion: `202` vertices, `10,303` edges, `b = 102`, so `400b ≤ n²`
--while `2b > n` and `3600b > n²`. It fails the earlier linear and quadratic bounds. It has no
--missing crossing pair and already satisfies the earlier `Phase` criterion. -/
theorem witness_202 :
    ∃ G : SimpleGraph (Fin 202), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 10303 ∧ (monoEdges G A).card = 102 ∧ Minimum G A ∧
      Nat.choose 202 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*202^2 ∧
      202 < 2*(monoEdges G A).card ∧ 202^2 < 3600*(monoEdges G A).card ∧ 400*(monoEdges G A).card ≤ 202^2 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 202 102 (by rw [Nat.choose_two_right]; decide)
  have d : Nat.choose 202 2 < 2*G.edgeFinset.card := by rw [Nat.choose_two_right,m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,
    by rw [b]; decide,by rw [b]; decide,?_⟩
  exact dbtl_of_sq_ge_400_tau_bip G (by rw [Fintype.card_fin]; exact d)
    ⟨A,by rw [b,Fintype.card_fin]; decide⟩

end Erdos167.OpenGap
