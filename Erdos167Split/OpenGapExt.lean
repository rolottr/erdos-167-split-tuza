import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep
import Erdos167Split.OpenGap

/-!
# Four sufficient conditions for dense graphs

Write b for the fewest edges whose deletion makes the graph bipartite. The
order-twelve criterion allows b ≤ 5. For n ≥ 12 the linear test is 18b < 7n,
and for n ≥ 75 the second linear test is 2b ≤ n. The quadratic test
3600b ≤ n² applies at every order and extends beyond the latter for n ≥ 1801.
The proofs require no external enumeration. No full order n ≥ 12 is settled.
-/

open SimpleGraph Finset
namespace Erdos167.OpenGap
open DBTLPrep (cutEdges SatisfiesDBTL)
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/- Local versions of private cut, stability and matching lemmas. -/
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

/-- Partial Hall matching by adjoining d universal colours. -/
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

private lemma hit (A : Finset V) {e : Sym2 V} (he : e ∈ inside H A)
    {v : V} (hv : v ∈ Aᶜ) (h : v ∉ choices H Aᶜ e) :
    ∃ u ∈ miss H A v, u ∈ e.toFinset := by
  have hn : ¬ ∀ u ∈ e.toFinset, H.Adj v u := fun p => h (mem_filter.mpr ⟨hv,p⟩)
  push Not at hn
  obtain ⟨u,hu,ha⟩ := hn
  exact ⟨u,mem_filter.mpr ⟨(mem_filter.mp he).2 hu,ha⟩,hu⟩

private lemma star_size (A : Finset V) {J : Finset (Sym2 V)} (_sub : J ⊆ inside H A)
    {u : V} (hub : ∀ e ∈ J, u ∈ e.toFinset) {B : Finset V}
    (leaf : ∀ v, s(u,v) ∈ J → v ∈ B) : J.card ≤ B.card := by
  refine card_le_card_of_surjOn (fun v => s(u,v)) ?_
  intro e he
  have h := Sym2.other_spec (Sym2.mem_toFinset.mp (hub e he))
  exact ⟨_,leaf _ (h.symm ▸ mem_coe.mp he),h⟩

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

private def Slack (A : Finset V) (d : ℕ) :=
  ∀ v ∈ A, (nbr H A v).card + g H Aᶜ v ≤ Aᶜ.card + d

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
  preserve : ∀ d, Slack H A d → Slack G A d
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
  · intro d st v hv
    have h := st v hv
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
    simpa only [g,eq,eq'] using h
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
  preserve : ∀ d, Slack H A d → Slack G A d

private lemma start (A : Finset V) : Stage H A H 0 :=
  ⟨le_rfl,le_rfl,rfl,rfl,rfl,fun _ h => h⟩

private lemma advance {A : Finset V} {e : Sym2 V} {z : V}
    {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj] {s : ℕ}
    (a : Step H A e z G) (he : e ∈ inside H A) (hz : z ∈ Aᶜ)
    (b : Stage G A J s) : Stage H A J (s+1) := by
  refine ⟨b.le.trans a.le,by have := a.pack; have := b.pack; omega,?_,
    b.other.trans a.other,?_,fun d h => b.preserve d (a.preserve d h)⟩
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

private lemma debit {G : SimpleGraph V} [DecidableRel G.Adj] {s d : ℕ}
    {A : Finset V} (a : Stage H A G s) (h : Slack H Aᶜ 0)
    (c : ∀ v ∈ Aᶜ, g G A v ≤ g H A v + d) : Slack G Aᶜ d := by
  intro v hv
  have eq : nbr G Aᶜ v = nbr H Aᶜ v := by
    ext w
    have e := Iff.of_eq (congrArg (fun S => s(v,w) ∈ S) a.other)
    simp only [ins,nbr,mem_filter,hv] at e ⊢
    tauto
  have := h v hv
  rw [eq,compl_compl]
  rw [compl_compl] at this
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

private lemma assigned (A : Finset V) (S : Finset (Sym2 V)) (f : Sym2 V → V)
    (sub : S ⊆ inside H A) (fi : Set.InjOn f S) (ok : ∀ e ∈ S, f e ∈ choices H Aᶜ e) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj,
      Stage H A G S.card ∧ ∀ v ∈ Aᶜ, g G A v = g H A v + if v ∈ S.image f then 2 else 0 := by
  classical
  induction S using Finset.induction_on generalizing H with
  | empty => exact ⟨H,_,by simpa using start H A,by simp⟩
  | @insert e S ne ih =>
    obtain ⟨G,dec,a⟩ := step H A e (sub (mem_insert_self ..)) _ (ok e (mem_insert_self ..))
    have dif (i) (hi : i ∈ S) : f i ≠ f e :=
      fun h => ne (fi (mem_insert_of_mem hi) (mem_insert_self ..) h ▸ hi)
    have t : S ⊆ inside G A := by
      rw [a.erase]
      exact fun i hi => mem_erase.mpr ⟨by grind,sub (mem_insert_of_mem hi)⟩
    obtain ⟨J,d,b,c⟩ := ih G t (fi.mono (by intro i h; exact mem_insert_of_mem h))
      (fun i hi => a.keep i _ (ok i (mem_insert_of_mem hi)) (t hi) (dif i hi))
    rw [card_insert_of_notMem ne]
    refine ⟨J,d,advance H a (sub (mem_insert_self ..))
      (mem_filter.mp (ok e (mem_insert_self ..))).1 b,?_⟩
    intro v hv
    have no : f e ∉ S.image f := fun h => by
      obtain ⟨i,hi,h⟩ := mem_image.mp h
      exact dif i hi h
    rw [c v hv,a.col v hv,image_insert]
    simp only [mem_insert]
    split_ifs <;> grind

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
    (d : ℕ) (st : Slack H A d) (bl : Block H A C) (k : 0 < (inside H A).card) :
    ∃ l a : ℕ, 1 ≤ l ∧ (inside H A).card ≤ l*a ∧
      C.card*l + (a-d-(Aᶜ.card-C.card))*(a-l) ≤ r H A ∧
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
      ((charge _ ds _ _ lo high).trans (sum_le_sum_of_subset sub))
  exact (Nat.mul_le_mul_right _ cnt).trans
    ((lower_sum D _ a high).trans (sum_le_sum_of_subset (ds.trans sub)))

private lemma sides (n m b x y r z : ℕ) (size : x+y=n)
    (cnt : r+m=x*y+b) (dense : n.choose 2 < 2*m)
    (big : n < 3*b) (sq : 3600*b ≤ n^2) (sz : z = b.sqrt+1) :
    20 ≤ z ∧ b ≤ z*z ∧ 27*z ≤ x ∧ 27*z ≤ y ∧ 4*r ≤ 7*b := by
  have t := Nat.sqrt_le b
  have u := Nat.lt_succ_sqrt b
  rw [Nat.succ_eq_add_one,← sz] at u
  have nn : 1200 < n := by
    by_contra! h
    nlinarith only [big,h,sq]
  have zz : 20 ≤ z := by nlinarith only [nn,big,u]
  have nz : 60*z ≤ n+60 := by rw [sz]; nlinarith only [t,sq]
  have eq := twice n
  have d : 4*r + x^2+y^2 ≤ 7*b+2*x*y := by
    linarith only [cnt,dense,eq,big,congrArg (· ^2) size]
  have dif : x^2+y^2 ≤ 9*z*z+2*x*y := by linarith only [d,u,Nat.zero_le r]
  have p : x ≤ y+3*z := by nlinarith only [dif]
  have q : y ≤ x+3*z := by nlinarith only [dif]
  exact ⟨zz,u.le,by omega,by omega,by linarith only [d,sq_nonneg ((x:ℤ)-y)]⟩

private lemma smallLoss (A C : Finset V) (sub : C ⊆ Aᶜ)
    (d b z : ℕ) (st : Slack H A d) (bl : Block H A C)
    (zz : 20 ≤ z) (bz : b ≤ z*z) (width : 26*z ≤ C.card)
    (deb : d+(Aᶜ.card-C.card) ≤ z+2) (budget : 4*r H A ≤ 11*b) :
    4*(inside H A).card ≤ b := by
  by_cases k : 0 < (inside H A).card
  · obtain ⟨l,a,_,ka,lo,hi⟩ := loss H A C sub (card_pos.mp (by omega)) d st bl k
    have da : a ≤ a-d-(Aᶜ.card-C.card) + z+2 := by omega
    have bound : 3*a ≤ 7*z := by
      by_contra! no
      have ha : 74*z ≤ 60*(a-d-(Aᶜ.card-C.card)) := by omega
      nlinarith only [Nat.mul_le_mul ha no.le,hi,budget,bz,zz]
    have w := Nat.mul_le_mul_right l width
    have v := Nat.mul_le_mul_left l bound
    nlinarith only [ka,w,v,show C.card*l ≤ r H A by omega,budget,Nat.zero_le b]
  omega

/- Run greedy with a per-column budget. At most z columns can saturate. -/
private lemma capped (A : Finset V) (M z : ℕ) (p : 0 < M) (cz : 2*trianglePackingNumber H ≤ (2*M-1)*z) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∃ s C,
      Stage H A G s ∧ C ⊆ Aᶜ ∧ Aᶜ.card ≤ C.card+z ∧ Block G A C ∧
      ∀ v ∈ Aᶜ, g G A v ≤ g H A v + 2*M := by
  obtain ⟨G,dec,s,a,c,b⟩ := greedy H A (fun v => g H A v + 2*M) (by intros; omega)
  let C := Aᶜ.filter fun v => g G A v + 2 ≤ g H A v + 2*M
  have sub : C ⊆ Aᶜ := filter_subset _ _
  refine ⟨G,dec,s,C,a,sub,?_,b,c⟩
  have l := lower_sum (Aᶜ \ C) (fun v => g G A v - g H A v) (2*M-1) (by
    intro v hv
    have n := mem_sdiff.mp hv
    have : ¬ g G A v + 2 ≤ g H A v + 2*M := fun t => n.2 (mem_filter.mpr ⟨n.1,t⟩)
    omega)
  have w := l.trans (sum_le_sum_of_subset (show Aᶜ \ C ⊆ Aᶜ from sdiff_subset))
  have eq : (∑ v ∈ Aᶜ, (g G A v - g H A v)) + r H A = r G A := by
    unfold r
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (inc H a.le A v)
  have := a.budget
  have := a.pack
  rw [card_sdiff_of_subset sub] at w
  by_contra! no
  have bad := Nat.mul_lt_mul_of_pos_right (show z < Aᶜ.card-C.card by omega)
    (show 0 < 2*M-1 by omega)
  rw [mul_comm z] at bad
  omega

private lemma flipMin (A : Finset V) (h : Minimum H A) : Minimum H Aᶜ :=
  fun B => (flip H A).le.trans (h B)

private lemma fail (A : Finset V) (no : ¬ SatisfiesDBTL H) :
    2*trianglePackingNumber H < (monoEdges H A).card := by
  obtain ⟨P,p,c⟩ := exists_max_trianglePacking H
  exact lt_of_not_ge fun h => no ⟨A,P,p,c.symm ▸ h⟩

private lemma size (A : Finset V) : A.card+Aᶜ.card = Fintype.card V := by
  rw [card_compl]; have := card_le_univ A; omega

/-- A strictly dense graph satisfies DBTL when 3600b ≤ n², where b is its bipartite deletion number. -/
theorem dbtl_of_sq_ge_3600_tau_bip
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 3600*(monoEdges H A).card ≤ (Fintype.card V)^2) : SatisfiesDBTL H := by
  obtain ⟨B,hb⟩ := w
  obtain ⟨A,hm⟩ := minimum H
  let b := (monoEdges H A).card
  by_cases small : 3*b ≤ Fintype.card V
  · exact dbtl_of_n_ge_three_tau_bip H dense ⟨A,small⟩
  have sq : 3600*b ≤ (Fintype.card V)^2 := (Nat.mul_le_mul_left _ (hm B)).trans hb
  let z := b.sqrt+1
  obtain ⟨zz,bz,x,y,rr⟩ := sides _ _ b _ _ _ z (size A) (total H A) dense
    (lt_of_not_ge small) sq rfl
  by_contra no
  have bad : 2*trianglePackingNumber H < b := fail H A no
  let M := (z+2)/2
  have cz : 2*trianglePackingNumber H ≤ (2*M-1)*z :=
    bad.le.trans (bz.trans (Nat.mul_le_mul_right _ (by unfold M; omega)))
  obtain ⟨G,dec,s,C,c,sub,wd,bl,cap⟩ := capped H A M z (by unfold M; omega) cz
  obtain ⟨J,d,t,u,v⟩ := free G Aᶜ
  have := c.pack
  have := u.pack
  have := c.budget
  have := u.budget
  rw [swapR G] at this
  have l := smallLoss G A C sub 0 b z (c.preserve _ (slack0 H A hm)) bl zz bz
    (by omega) (by omega) (by omega)
  have q := smallLoss J Aᶜ Aᶜᶜ (Subset.refl _) (2*M) b z
    (u.preserve _ (debit H c (slack0 H Aᶜ (flipMin H A hm)) cap)) v zz bz
    (by rw [compl_compl]; omega) (by unfold M; omega) (by omega)
  have t1 := u.count
  rw [c.other] at t1
  have := c.count
  have pb : (inside H A).card + (inside H Aᶜ).card = b := part H A
  omega

private lemma thin (A : Finset V) (hs : Stable H A) (F : ℕ)
    (hr : r H A < Aᶜ.card + (F+1)*F)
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
  change (∑ v ∈ Aᶜ, g v) < _ at hr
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
  omega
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


/- A maximum system of representatives. If an unused column misses only one
row, the deficient Hall family is a star and thin bounds its deficiency. -/
private lemma first (A : Finset V) (hm : Minimum H A) [Nonempty V]
    (short : trianglePackingNumber H < (inside H A).card) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∃ s U,
      Stage H A G s ∧ U ⊆ Aᶜ ∧ U.card = s ∧
      (∀ v ∈ U, ∃ e ∈ inside H A, v ∈ choices H Aᶜ e) ∧
      (∀ v ∈ Aᶜ, g G A v = g H A v + if v ∈ U then 2 else 0) ∧
      (∀ v ∈ Aᶜ, (if v ∈ U then 2 else 1) ≤ g G A v) ∧
      (Aᶜ.card + (inside G A).card*((inside G A).card-1) ≤ r H A ∨
       ∀ v ∈ Aᶜ, 2 ≤ g G A v) := by
  let E := inside H A
  let L := choices H Aᶜ
  obtain ⟨S,sub,f,fi,ok,_,top,block⟩ :=
    maximal E L E.card (fun J hj => (card_le_card hj).trans (Nat.le_add_left _ _))
  obtain ⟨G,d,a,q⟩ := assigned H A S f sub fi ok
  let U := S.image f
  have us : U ⊆ Aᶜ := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (ok e he)).1
  have uc : U.card = S.card := card_image_iff.mpr fi
  have sc : S.card < E.card := by have := a.pack; unfold E; omega
  refine ⟨G,d,S.card,U,a,us,uc,?_,q,?_,?_⟩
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
  have r0 : r H A < Aᶜ.card + (F+1)*F := by
    rw [show F+1 = (inside G A).card by have := a.count; unfold F E at *; omega]
    exact lt_of_not_ge small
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

/- A large family of blocked requests either concentrates on the maximum
excess vertex or pays at least three half-edge charges. -/
private lemma bigStar (A : Finset V) (bl : Block H Aᶜ Aᶜᶜ)
    (st : Slack H Aᶜ 2) (f : V → ℕ) (hi : ∀ v ∈ Aᶜ, g H A v ≤ f v+2)
    (low : ∀ v ∈ Aᶜ, f v ≤ g H A v)
    (j : ℕ) (j0 : 10 ≤ j) (cnt : j ≤ (inside H Aᶜ).card) :
    3*A.card ≤ 2*(∑ i ∈ Aᶜ, f i)+12 ∨
    A.card+j ≤ (∑ i ∈ Aᶜ, f i) := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inside H Aᶜ).card by omega)
  induction e using Sym2.ind with
  | h u v =>
  obtain ⟨_,hu,hv⟩ := (ins H Aᶜ _ _).mp he
  obtain ⟨w,hw,mx⟩ := exists_max_image Aᶜ f ⟨u,hu⟩
  have h := (edgeBound H A bl f hi he).1
  have fw : A.card ≤ 2*f w+4 := by have := mx u hu; have := mx v hv; omega
  apply or_iff_not_imp_left.mpr
  intro small
  have hub : ∀ i ∈ inside H Aᶜ, w ∈ i.toFinset := by
    intro i hi'
    induction i using Sym2.ind with
    | h a b =>
      rw [ends,mem_insert,mem_singleton]
      by_contra! no
      obtain ⟨ab,ha,hb⟩ := (ins H Aᶜ _ _).mp hi'
      have q := sum_le_sum_of_subset (f := f)
        (show ({w,a,b} : Finset V) ⊆ Aᶜ from insert_subset hw (insert_subset ha (singleton_subset_iff.mpr hb)))
      rw [sum_insert (by simp [no]),sum_pair ab.ne] at q
      have := (edgeBound H A bl f hi hi').1
      omega
  have deg : j ≤ (nbr H Aᶜ w).card := by
    refine cnt.trans (star_size H _ (Subset.refl _) hub ?_)
    intro i h
    obtain ⟨a,_,b⟩ := (ins H Aᶜ _ _).mp h
    exact mem_filter.mpr ⟨b,a⟩
  have t := st w hw
  rw [compl_compl] at t
  have leaf (i) (h : i ∈ nbr H Aᶜ w) : A.card ≤ f w + f i + 4 := by
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact (edgeBound H A bl f hi ((ins H _ _ _).mpr ⟨b,hw,a⟩)).1
  have lo : j ≤ A.card + 2 - g H A w := by omega
  have p := hi w hw
  have l := lower_sum (nbr H Aᶜ w) f (A.card-f w-4) (fun i h => by have := leaf i h; omega)
  have q := sum_le_sum_of_subset (f := f)
    (insert_subset hw (show nbr H Aᶜ w ⊆ Aᶜ from filter_subset _ _))
  rw [sum_insert (by simp [nbr])] at q
  have gg : f w ≤ g H A w := by exact low w hw
  have mul := Nat.mul_le_mul_right (A.card-f w-4) (show 10 ≤ (nbr H Aᶜ w).card by omega)
  omega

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

private lemma smallUsed (A U : Finset V) (bl : Block H Aᶜ Aᶜᶜ)
    (hi : ∀ v ∈ Aᶜ, (if v ∈ U then 2 else 1) ≤ g H A v)
    (us : U ⊆ Aᶜ) (uc : U.card ≤ 2)
    (budget : r H A+4 ≤ A.card + Aᶜ.card + U.card) :
    (inside H Aᶜ).card ≤ 1 := by
  let f (v : V) := g H A v - (if v ∈ U then 2 else 1)
  have bd (v) (hv : v ∈ Aᶜ) : g H A v ≤ f v+2 := by unfold f; split <;> omega
  have eq : r H A = (∑ i ∈ Aᶜ, f i) + (Aᶜ.card + U.card) := baseSum H A U us hi
  have sub (e) (h : e ∈ inside H Aᶜ) : e.toFinset = U := by
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨ab,ha,hb⟩ := (ins H Aᶜ _ _).mp h
      have := pairSum H A bl h
      have := (edgeBound H A bl f bd h).2
      have x := bd a ha
      have y := bd b hb
      have aa : a ∈ U := by by_contra no; unfold f at *; rw [ite_eq_right no] at x this; omega
      have bb : b ∈ U := by by_contra no; unfold f at *; rw [ite_eq_right no] at y this; omega
      rw [ends]
      exact eq_of_subset_of_card_le (insert_subset aa (singleton_subset_iff.mpr bb)) (by simpa [ab.ne] using uc)
  rw [card_le_one]
  intro a ha b hb
  have e := (sub a ha).trans (sub b hb).symm
  apply Sym2.ext; intro x; simpa using (show x ∈ a.toFinset ↔ x ∈ b.toFinset by rw [e])

private lemma nonemptyBound (A : Finset V) (bl : Block H Aᶜ Aᶜᶜ)
    (f : V → ℕ) (hi : ∀ v ∈ Aᶜ, g H A v ≤ f v+2)
    (pos : 0 < (inside H Aᶜ).card) : A.card ≤ (∑ i ∈ Aᶜ, f i)+4 := by
  obtain ⟨e,he⟩ := card_pos.mp pos
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨x,y⟩ := edgeBound H A bl f hi he
    omega

private def Band (n b : ℕ) := 12 ≤ n ∧ n < 3*b ∧
  (18*b < 7*n ∨ 75 ≤ n ∧ 2*b ≤ n)

private lemma parabola (n m b x y r i : ℕ) (size : x+y=n)
    (cnt : r+m=x*y+b) (dense : n.choose 2 < 2*m) :
    4*r+2*i*n+2 ≤ 4*i*y+4*b+n+i*i := by
  linarith only [sq_nonneg ((x:ℤ)-y-i),cnt,twice n,
    show n.choose 2 + 1 ≤ 2*m from dense,congrArg (· ^2) size,congrArg (· * i) size]

private lemma tangent (a l t : ℕ) : 2*t*a ≤ a*(a-l)+l*a+t*t := by
  nlinarith only [sq_nonneg ((a:ℤ)-t),Nat.mul_le_mul_left a (show a ≤ a-l+l by omega)]

/- The quadratic bounds eliminate the cut sizes without enumeration. -/
private lemma oneCalc (n b r y p s a l : ℕ) (band : Band n b)
    (p0 : 2*p < b) (lo : 2*y ≤ r+2*s) (l0 : 1 ≤ l)
    (c : y*l+a*(a-l) ≤ r+2*p)
    (par : ∀ i : ℕ, 4*r+2*i*n+2 ≤ 4*i*y+4*b+n+i*i) :
    l*a ≤ s := by
  obtain ⟨hn,_,bb⟩ := band
  have u := par 1
  have v := par 2
  have w := par 3
  have ll : l ≤ 2 := by
    by_contra! no
    have := Nat.mul_le_mul_left y (show 3 ≤ l by omega)
    rw [mul_comm y 3] at this
    omega
  rcases (show l = 1 ∨ l = 2 by omega) with rfl|rfl
  · rw [mul_one] at c
    rw [one_mul]
    have := tangent a 1 3
    have := tangent a 1 5
    omega
  rw [mul_comm y] at c
  have := tangent a 2 2
  have := tangent a 2 3
  have := tangent a 2 5
  have := tangent a 2 6
  omega

private lemma starCalc (n b r y p s e : ℕ) (band : Band n b)
    (p0 : 2*p < b) (k : b ≤ 2*(s+e)) (star : y+e*(e-1) ≤ r)
    (rev : 4*r+4*y+1 ≤ 4*b+3*n)
    (par : ∀ i : ℕ, 4*r+2*i*n+2 ≤ 4*i*y+4*b+n+i*i) :
    p+e < b ∧ (n+s > r+2*p+4 ∨
      (s ≤ 2 ∧ p+e+2 ≤ b ∧ r+2*p+4 ≤ n+s) ∨
      (p+e+10 ≤ b ∧ 2*(r+2*p)+12+y < 3*n+2*s ∧ r+2*p+p+e < n+s+b)) := by
  obtain ⟨hn,nb,bb⟩ := band
  have a := par 0
  have c := par 1
  have d := tangent e 1 2
  have f := tangent e 1 3
  have h := tangent e 1 5
  have m := tangent e 1 6
  have := tangent e 1 4
  rcases bb with h1|h1
  · by_cases sm : e ≤ 3
    · by_cases tiny : b ≤ 10
      · have : 5 ≤ b := by omega
        interval_cases b <;> omega
      interval_cases e <;> omega
    omega
  omega

private lemma one (A : Finset V) (hm : Minimum H A)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (band : Band (Fintype.card V) (monoEdges H A).card)
    (bad : 2*trianglePackingNumber H < (monoEdges H A).card)
    (s : ℕ) (lo : 2*Aᶜ.card ≤ r H A+2*s) :
    (inside H A).card ≤ trianglePackingNumber H+s := by
  obtain ⟨G,dec,t,a,bl⟩ := free H A
  have := a.pack
  have := a.count
  by_contra! no
  have pos : Aᶜ.Nonempty := by
    apply card_pos.mp
    have := parabola _ _ _ _ _ _ 3 (size A) (total H A) dense
    obtain ⟨_,_,_⟩ := band
    omega
  obtain ⟨l,u,l0,k,c,_⟩ := loss G A Aᶜ (Subset.refl _) pos 0
    (a.preserve 0 (slack0 H A hm)) bl (by omega)
  simp only [Nat.sub_self,Nat.sub_zero,a.budget] at c
  have := oneCalc _ _ _ _ _ s u l band bad lo l0 (by omega)
    (fun i => parabola _ _ _ _ _ _ i (size A) (total H A) dense)
  omega

private lemma starEnd (A U : Finset V) (us : U ⊆ Aᶜ)
    (hi : ∀ v ∈ Aᶜ, (if v ∈ U then 2 else 1) ≤ g H A v)
    (bl : Block H Aᶜ Aᶜᶜ) (st : Slack H Aᶜ 2)
    (n b R p e : ℕ) (sz : A.card+Aᶜ.card=n)
    (cnt : b ≤ (inside H Aᶜ).card+p+e) (bd : r H A ≤ R+2*p)
    (result : p+e < b ∧ (n+U.card > R+2*p+4 ∨
      (U.card ≤ 2 ∧ p+e+2 ≤ b ∧ R+2*p+4 ≤ n+U.card) ∨
      (p+e+10 ≤ b ∧ 2*(R+2*p)+12+Aᶜ.card < 3*n+2*U.card ∧ R+2*p+p+e < n+U.card+b))) :
    False := by
  let f (v : V) := g H A v - (if v ∈ U then 2 else 1)
  have h (v) (_ : v ∈ Aᶜ) : g H A v ≤ f v+2 := by unfold f; split <;> omega
  have eq : r H A = (∑ i ∈ Aᶜ, f i)+(Aᶜ.card+U.card) := baseSum H A U us hi
  obtain ⟨j,a|a|a⟩ := result
  · have := nonemptyBound H A bl f h (by omega)
    omega
  · have := smallUsed H A U bl hi us a.1 (by omega)
    omega
  have := bigStar H A bl st f h (fun _ _ => Nat.sub_le ..) (b-(p+e)) (by omega) (by omega)
  omega

private lemma joint (A : Finset V) (hm : Minimum H A)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (band : Band (Fintype.card V) (monoEdges H A).card)
    (k : (monoEdges H A).card ≤ 2*(inside H A).card) : SatisfiesDBTL H := by
  by_contra no
  have bad := fail H A no
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := band.1; omega)
  obtain ⟨G,dec,s,U,c,sub,uc,_,cap,base,alt⟩ := first H A hm (by omega)
  obtain ⟨J,d,t,u,v⟩ := free G Aᶜ
  have st := u.preserve 2 (debit H c (slack0 H Aᶜ (flipMin H A hm)) (fun i h => by rw [cap i h]; split <;> omega))
  have pk := u.pack
  have pk' := c.pack
  have t1 := u.count
  rw [c.other] at t1
  have t2 := c.count
  have pb := part H A
  have w := u.budget
  rw [swapR,swapR,c.budget] at w
  have sz := size A
  have par := fun i => parabola _ _ _ _ _ _ i sz (total H A) dense
  rcases alt with thin|thick
  · have rev := parabola _ _ _ _ _ _ 1 (size Aᶜ) (total H Aᶜ) dense
    rw [swapR,flip,compl_compl] at rev
    have result := starCalc _ _ _ _ _ U.card (inside G A).card band bad (by omega)
      thin (by omega) par
    exact starEnd J A U sub (fun i h => (base i h).trans (inc G u.le A i)) v st
      _ _ _ _ _ sz (by omega) (by omega) result
  have l := lower_sum Aᶜ (g G A) 2 thick
  change _ ≤ r G A at l
  rw [c.budget,mul_comm] at l
  have cnt := one H A hm dense band bad s l
  let f (i : V) := g J A i - 2
  have q := nonemptyBound J A v f (by intros; unfold f; omega) (by omega)
  have eq : (∑ i ∈ Aᶜ, f i) + 2*Aᶜ.card = r J A := by
    rw [mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_congr rfl fun i h => Nat.sub_add_cancel ((thick i h).trans (inc G u.le A i))
  have := par 1
  obtain ⟨_,_,_⟩ := band
  omega

private lemma linear (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 12 ≤ Fintype.card V ∧ (18*(monoEdges H A).card < 7*Fintype.card V ∨
      75 ≤ Fintype.card V ∧ 2*(monoEdges H A).card ≤ Fintype.card V)) : SatisfiesDBTL H := by
  obtain ⟨B,hb⟩ := w
  obtain ⟨A,h⟩ := minimum H
  by_cases small : 3*(monoEdges H A).card ≤ Fintype.card V
  · exact dbtl_of_n_ge_three_tau_bip H dense ⟨A,small⟩
  have b : Band (Fintype.card V) (monoEdges H A).card := by
    have := h B
    unfold Band
    omega
  by_cases k : (monoEdges H A).card ≤ 2*(inside H A).card
  · exact joint H A h dense b k
  exact joint H Aᶜ (flipMin H A h) dense (by rw [flip]; exact b)
    (by rw [flip]; have := part H A; omega)

/-- A strictly dense graph satisfies DBTL when n ≥ 12 and 18b < 7n, where b is its bipartite deletion number. -/
theorem dbtl_of_seven_n_gt_eighteen_tau_bip (hn : 12 ≤ Fintype.card V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 18*(monoEdges H A).card < 7*Fintype.card V) : SatisfiesDBTL H := by
  obtain ⟨A,a⟩ := w
  exact linear H dense ⟨A,hn,.inl a⟩

/-- A strictly dense graph satisfies DBTL when n ≥ 75 and 2b ≤ n, where b is its bipartite deletion number. -/
theorem dbtl_of_n_ge_two_tau_bip_ge_75 (hn : 75 ≤ Fintype.card V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 2*(monoEdges H A).card ≤ Fintype.card V) : SatisfiesDBTL H := by
  obtain ⟨A,a⟩ := w
  exact linear H dense ⟨A,by omega,.inr ⟨hn,a⟩⟩

private lemma fullChoice (A : Finset V) {z : V} (hz : z ∈ Aᶜ) (h : g H A z = 0)
    {e : Sym2 V} (he : e ∈ inside H A) : z ∈ choices H Aᶜ e := by
  refine mem_filter.mpr ⟨hz,fun i hi => ?_⟩
  by_contra no
  have t : i ∈ miss H A z := mem_filter.mpr ⟨(mem_filter.mp he).2 hi,no⟩
  exact notMem_empty _ (card_eq_zero.mp h ▸ t)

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
    (x : A.card = 6) (y : Aᶜ.card = 6) (k : (inside H A).card = 3)
    (j : (inside H Aᶜ).card = 2) (rr : r H A ≤ 7) (uc : U.card = 2)
    (used : ∀ v ∈ U, ∃ e ∈ inside H A, v ∈ choices H Aᶜ e)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Stage H A G 2)
    (q : ∀ v ∈ Aᶜ, g G A v = g H A v + if v ∈ U then 2 else 0)
    (base : ∀ v ∈ Aᶜ, (if v ∈ U then 2 else 1) ≤ g G A v) : False := by
  obtain ⟨w,u,adj,un⟩ := outside H Aᶜ U uc.le j.ge
  obtain ⟨a,hw,hu⟩ := (ins H Aᶜ _ _).mp adj
  have l := pairSum G A (blocked G Aᶜ (by have := c.pack; omega))
    (show s(w,u) ∈ inside G Aᶜ by rwa [c.other])
  rw [q w hw,q u hu,ite_eq_right un] at l
  let C := Aᶜ \ {w,u}
  have sub : ({w,u} : Finset V) ⊆ Aᶜ := insert_subset hw (singleton_subset_iff.mpr hu)
  have size : C.card = 4 := by simp [C,card_sdiff_of_subset sub,y,a.ne]
  have sum : (∑ i ∈ C, g H A i) + (g H A w + g H A u) = r H A := by
    simpa only [r,C,sum_pair a.ne] using sum_sdiff (f := g H A) sub
  have low : 4 ≤ g H A w + g H A u := by split at l <;> omega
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
  have big : 3 ≤ ∑ i ∈ C, g H A i := by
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
  exact noMixed H A p k.ge hz.1 f (Ne.symm hz.2.1) (Ne.symm hz.2.2) adj (by omega)
    he ok hv.1 vz hv.2.1 hv.2.2 small

private lemma five (A U : Finset V) (p : trianglePackingNumber H ≤ 2)
    (st : Slack H A 0) (y : Aᶜ.card = 5) (k : (inside H A).card = 5)
    (rr : r H A ≤ 6) (sub : U ⊆ Aᶜ) (uc : U.card = 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Stage H A G 2)
    (q : ∀ v ∈ Aᶜ, g G A v = g H A v + if v ∈ U then 2 else 0)
    (thick : ∀ v ∈ Aᶜ, 2 ≤ g G A v) : False := by
  have full (v) (hv : v ∈ U) : g H A v = 0 := by
    have l := lower_sum (Aᶜ.erase v) (g G A) 2 (fun i h => thick i (mem_erase.mp h).2)
    have h := sum_erase_add _ (g G A) (sub hv)
    rw [q v (sub hv),ite_eq_left hv] at h
    have := card_erase_add_one (sub hv)
    have t := c.budget
    unfold r at t rr
    omega
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  let C := Aᶜ \ U
  have size : C.card = 3 := by simp [C,card_sdiff_of_subset sub,y,uc]
  have bl : Block H A C := by
    intro e he v hv ok
    have vz : v ≠ z := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hz)
    have wv : w ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hw)
    obtain ⟨i,hi,en⟩ := exists_mem_ne (s := inside H A) (by omega) e
    obtain ⟨K,d',b',_,_,keep,t'⟩ := reserve H A p (by omega) (sub hz) (full z hz) he vz ok i
    have fk : g K A w = 0 := by
      unfold g
      rw [t' w (sub hw) ne.symm,ite_eq_right wv,union_empty]
      exact full w hw
    exact b' i (keep hi en) w (sub hw) (fullChoice K A (sub hw) fk (keep hi en))
  obtain ⟨l,a,hl,ka,t,_⟩ := loss H A C sdiff_subset (card_pos.mp (by omega)) 0 st bl (by omega)
  rw [size,y,show (5:ℕ)-3=2 by decide,Nat.sub_zero] at t
  have ll : l ≤ 2 := by omega
  rcases (show l = 1 ∨ l = 2 by omega) with rfl|rfl
  · rw [one_mul] at ka
    have := Nat.mul_le_mul (show 3 ≤ a-2 by omega) (show 4 ≤ a-1 by omega)
    omega
  have := Nat.mul_le_mul (show 1 ≤ a-2 by omega) (show 1 ≤ a-2 by omega)
  omega

private lemma twelve (A : Finset V) (hm : Minimum H A) (hn : Fintype.card V = 12)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (b : (monoEdges H A).card = 5) (k : 3 ≤ (inside H A).card) : SatisfiesDBTL H := by
  by_contra no
  have p : trianglePackingNumber H ≤ 2 := by have := fail H A no; omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨G,dec,s,U,c,sub,uc,used,q,base,alt⟩ := first H A hm (by omega)
  have pk := c.pack
  have ct := c.count
  have pb := part H A
  have sz := size A
  have par (i : ℕ) := parabola _ _ _ _ _ _ i sz (total H A) dense
  have h0 := par 0
  have h1 := par 1
  have h2 := par 2
  have h3 := par 3
  have rev := parabola _ _ _ _ _ _ 1 (size Aᶜ) (total H Aᶜ) dense
  rw [swapR,flip,compl_compl] at rev
  have bc := c.budget
  rcases alt with a|a
  · have e : (inside G A).card ≤ 1 := by
      by_contra! h
      have := Nat.mul_le_mul h (show 1 ≤ (inside G A).card-1 by omega)
      omega
    have sc : s = 2 := by omega
    subst s
    have bl := blocked G Aᶜ (by omega)
    have cc := c.other
    have j : (inside G Aᶜ).card = 2 := by rw [cc]; omega
    have t : 7 ≤ r H A := by
      by_contra! d
      have := smallUsed G A U bl base sub (by omega) (by omega)
      omega
    exact mixed H A U p (by omega) (by omega) (by omega) (by omega)
      (by omega) sc used G (sc ▸ c) q base
  have low := lower_sum Aᶜ (g G A) 2 a
  change _ ≤ r G A at low
  have sc : s = 2 := by omega
  subst s
  have y : Aᶜ.card = 5 := by omega
  have z : (inside G Aᶜ).card = 0 := by
    by_contra! h
    let f (i : V) := g G A i - 2
    have l := nonemptyBound G A (blocked G Aᶜ (by omega)) f
      (by intros; unfold f; omega) (by omega)
    have eq : (∑ i ∈ Aᶜ, f i) + 2*Aᶜ.card = r G A := by
      rw [mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
      exact sum_congr rfl fun i h => Nat.sub_add_cancel (a i h)
    omega
  rw [c.other] at z
  exact five H A U p (slack0 H A hm) y (by omega) (by omega) sub sc G (sc ▸ c) q a

/-- A strictly dense graph satisfies DBTL when n = 12 and b ≤ 5, where b is its bipartite deletion number. -/
theorem dbtl_of_card_eq_twelve_tau_bip_le (hn : Fintype.card V = 12)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, (monoEdges H A).card ≤ 5) : SatisfiesDBTL H := by
  obtain ⟨B,hb⟩ := w
  obtain ⟨A,h⟩ := minimum H
  have := h B
  by_cases sm : 3*(monoEdges H A).card ≤ Fintype.card V
  · exact dbtl_of_n_ge_three_tau_bip H dense ⟨A,sm⟩
  by_cases k : 3 ≤ (inside H A).card
  · exact twelve H A h hn dense (by omega) k
  exact twelve H Aᶜ (flipMin H A h) hn dense (by rw [flip]; omega)
    (by have := part H A; omega)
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

/-- Conditional split-graph reduction using n ≥ 12 and 18b < 7n. The remaining dense auxiliary graphs must satisfy DBTL. -/
theorem split_graph_tuza_of_seven_n_gt_eighteen_tau_bip (K : Finset V)
    (hn : 12 ≤ K.card) (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, 18*(monoEdges G A).card < 7*K.card) →
      SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, 18*(monoEdges G A).card < 7*K.card
  · exact dbtl_of_seven_n_gt_eighteen_tau_bip G (by simpa using hn) d (by simpa using h)
  exact rest G dense h

/-- An order-14 witness separating the numerical hypotheses. Its complete crossing part also satisfies the earlier Phase criterion. -/
theorem witness_14 :
    ∃ G : SimpleGraph (Fin 14), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 54 ∧ (monoEdges G A).card = 5 ∧ Minimum G A ∧
      Nat.choose 14 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*14^2 ∧
      14 < 3*(monoEdges G A).card ∧ 18*(monoEdges G A).card < 7*14 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 14 5 (by decide)
  have d : Nat.choose 14 2 < 2*G.edgeFinset.card := by rw [m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,by rw [b]; decide,?_⟩
  exact dbtl_of_seven_n_gt_eighteen_tau_bip G (by rw [Fintype.card_fin]; decide)
    (by rw [Fintype.card_fin]; exact d) ⟨A,by rw [b,Fintype.card_fin]; decide⟩

/-- Conditional split-graph reduction using n ≥ 75 and 2b ≤ n. The remaining dense auxiliary graphs must satisfy DBTL. -/
theorem split_graph_tuza_of_n_ge_two_tau_bip_ge_75 (K : Finset V)
    (hn : 75 ≤ K.card) (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, 2*(monoEdges G A).card ≤ K.card) →
      SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, 2*(monoEdges G A).card ≤ K.card
  · exact dbtl_of_n_ge_two_tau_bip_ge_75 G (by simpa using hn) d (by simpa using h)
  exact rest G dense h

/-- An order-76 witness separating the numerical hypotheses. Its complete crossing part also satisfies the earlier Phase criterion. -/
theorem witness_76 :
    ∃ G : SimpleGraph (Fin 76), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 1482 ∧ (monoEdges G A).card = 38 ∧ Minimum G A ∧
      Nat.choose 76 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*76^2 ∧
      7*76 < 18*(monoEdges G A).card ∧ 2*(monoEdges G A).card ≤ 76 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 76 38 (by decide)
  have d : Nat.choose 76 2 < 2*G.edgeFinset.card := by rw [m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,by rw [b],?_⟩
  exact dbtl_of_n_ge_two_tau_bip_ge_75 G (by rw [Fintype.card_fin]; decide)
    (by rw [Fintype.card_fin]; exact d) ⟨A,by rw [b,Fintype.card_fin]⟩

/-- Conditional split-graph reduction using 3600b ≤ n². The remaining dense auxiliary graphs must satisfy DBTL. -/
theorem split_graph_tuza_of_sq_ge_3600_tau_bip (K : Finset V)
    (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, 3600*(monoEdges G A).card ≤ K.card^2) →
      SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, 3600*(monoEdges G A).card ≤ K.card^2
  · exact dbtl_of_sq_ge_3600_tau_bip G d (by simpa using h)
  exact rest G dense h

/-- An order-1802 witness separating the numerical hypotheses. Its complete crossing part also satisfies the earlier Phase criterion. -/
theorem witness_1802 :
    ∃ G : SimpleGraph (Fin 1802), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 812703 ∧ (monoEdges G A).card = 902 ∧ Minimum G A ∧
      Nat.choose 1802 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*1802^2 ∧
      1800*1802 < 3600*(monoEdges G A).card ∧ 3600*(monoEdges G A).card ≤ 1802^2 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 1802 902 (by rw [Nat.choose_two_right]; decide)
  have d : Nat.choose 1802 2 < 2*G.edgeFinset.card := by rw [Nat.choose_two_right,m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,by rw [b]; decide,?_⟩
  exact dbtl_of_sq_ge_3600_tau_bip G
    (by rw [Fintype.card_fin]; exact d) ⟨A,by rw [b,Fintype.card_fin]; decide⟩

/-- Conditional split-graph reduction using n = 12 and b ≤ 5. The remaining dense auxiliary graphs must satisfy DBTL. -/
theorem split_graph_tuza_of_card_eq_twelve_tau_bip_le (K : Finset V)
    (hn : K.card = 12) (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, (monoEdges G A).card ≤ 5) →
      SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, (monoEdges G A).card ≤ 5
  · exact dbtl_of_card_eq_twelve_tau_bip_le G (by simpa using hn) d (by simpa using h)
  exact rest G dense h

/-- An order-12 witness separating the numerical hypotheses. Its complete crossing part also satisfies the earlier Phase criterion. -/
theorem witness_12 :
    ∃ G : SimpleGraph (Fin 12), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 41 ∧ (monoEdges G A).card = 5 ∧ Minimum G A ∧
      Nat.choose 12 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*12^2 ∧
      7*12 ≤ 18*(monoEdges G A).card ∧ (monoEdges G A).card ≤ 5 ∧ SatisfiesDBTL G := by
  obtain ⟨G,dec,A,m,b,h⟩ := witness 12 5 (by decide)
  have d : Nat.choose 12 2 < 2*G.edgeFinset.card := by rw [m]; decide
  refine ⟨G,dec,A,m,b,h,d,by rw [m]; decide,by rw [b]; decide,by rw [b],?_⟩
  exact dbtl_of_card_eq_twelve_tau_bip_le G (by rw [Fintype.card_fin])
    (by rw [Fintype.card_fin]; exact d) ⟨A,by rw [b]⟩

end Erdos167.OpenGap
