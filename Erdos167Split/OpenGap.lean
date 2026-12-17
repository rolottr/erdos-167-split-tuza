import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep

/-!
# Conditional criteria for dense graphs

A dense graph has more than half of all pairs as edges. DBTL asks for a cut whose
internal edges number at most twice the size of an edge-disjoint triangle packing.
We prove sufficient conditions using local cut stability, Hall’s theorem, and packings
in nearly complete graphs. These criteria leave cases open at every order n ≥ 12.
The split-graph reductions assume DBTL for the remaining dense graphs on the clique part.
-/

open SimpleGraph Finset
namespace Erdos167.OpenGap
open DBTLPrep (cutEdges SatisfiesDBTL)
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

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

noncomputable def monoEdges (A : Finset V) := H.edgeFinset \ cutEdges H A

def inside (A : Finset V) := H.edgeFinset.filter (fun e => e.toFinset ⊆ A)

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

def nbr (A : Finset V) (v : V) := A.filter (H.Adj v)
def miss (A : Finset V) (v : V) := A.filter (fun u => ¬ H.Adj v u)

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

def Stable (A : Finset V) : Prop :=
  ∀ v ∈ A, (nbr H A v).card ≤ (nbr H Aᶜ v).card

noncomputable def Minimum (A : Finset V) : Prop :=
  ∀ B, (monoEdges H A).card ≤ (monoEdges H B).card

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

def choices (Y : Finset V) (e : Sym2 V) :=
  Y.filter fun v => ∀ u ∈ e.toFinset, H.Adj v u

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

private lemma deficit (n x y r m b : ℕ) (size : x+y=n)
    (count : r+m=x*y+b) (dense : n.choose 2 < 2*m)
    (small : 4 ≤ n ∨ r = 0) (hy : 0 < y) :
    r < y + (b/2+1)*(b/2) := by
  rcases small with hn|hr
  · have sq : 4*(x*y) + 2*n ≤ n^2+1+4*y := by
      nlinarith [sq_nonneg ((x:ℤ)-y-1)]
    have c := twice n
    have d : r+2 ≤ y+b := by omega
    have u := Nat.le_mul_self (b/2)
    nlinarith [show b ≤ 2*(b/2)+1 by omega]
  omega

private lemma lower_sum {α : Type*} (S : Finset α) (g : α → ℕ) (k : ℕ)
    (h : ∀ i ∈ S, k ≤ g i) : S.card*k ≤ ∑ i ∈ S, g i := by
  simpa using (sum_le_sum h : (∑ _i ∈ S, k) ≤ ∑ i ∈ S, g i)

/-- If Hall fails, some column outside the union misses just one row.
That row meets the entire family. Its neighbours outside the union
must miss every leaf. -/
private lemma loss (A : Finset V) (hs : Stable H A) (F : ℕ)
    (hr : (∑ v ∈ Aᶜ, (miss H A v).card) < Aᶜ.card + (F+1)*F)
    (hy : (∑ v ∈ Aᶜ, (miss H A v).card) + 2*(inside H A).card <
      2*Aᶜ.card + 2*F + 2)
    (J : Finset (Sym2 V)) (sub : J ⊆ inside H A) :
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
  change (∑ v ∈ Aᶜ, g v) + _ < _ at hy
  change (∑ v ∈ Aᶜ, g v) < _ at hr
  change _ ≤ W.card at wl
  have low : ∃ v ∈ W, g v ≤ 1 := by
    by_contra! no
    have := lower_sum W g 2 no
    omega
  have cover : ∀ v ∈ W, ∀ e ∈ J, ∃ u ∈ miss H A v, u ∈ e.toFinset := by
    intro v hv e he
    exact hit H A (sub he) (ws hv) (fun h => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨e,he,h⟩))
  obtain ⟨z,hz,hg⟩ := low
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
      ∀ e ∈ E, e ∉ S → L e ⊆ S.image f := by
  classical
  let B := E.powerset.filter fun (S : Finset α) => ∃ f : α → β, Set.InjOn f S ∧ ∀ e ∈ S, f e ∈ L e
  obtain ⟨R,hr,g,gi,hg,dr⟩ := hall E L d bound
  have rb : R ∈ B := mem_filter.mpr ⟨mem_powerset.mpr hr,g,gi,hg⟩
  obtain ⟨S,hS,top⟩ := exists_max_image B card ⟨R,rb⟩
  obtain ⟨sub,f,fi,hf⟩ := mem_filter.mp hS
  have se := mem_powerset.mp sub
  refine ⟨S,se,f,fi,hf,by have := top R rb; omega,?_⟩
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

omit [Fintype V] in
private lemma twoEnds (e : Sym2 V) : e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with
  | h a b => rw [ends]; exact (card_insert_le _ _).trans (by simp)

private def avail (A : Finset V) (S : Finset (Sym2 V)) (f : Sym2 V → V) (i : Sym2 V) :=
  (A \ i.toFinset.biUnion (miss H A)) \
    (S.filter fun e => f e ∈ i.toFinset).biUnion Sym2.toFinset

/-- A blocked X request certifies one hole in each unused column.
A Y request meets at most two used columns, each costing two rows. -/
private lemma remaining (A : Finset V) (S : Finset (Sym2 V)) (f : Sym2 V → V)
    (fi : Set.InjOn f S) (e : Sym2 V) (he : e ∈ inside H A)
    (blocked : choices H Aᶜ e ⊆ S.image f) (h : ℕ) (sh : S.card < h)
    (room : (∑ v ∈ Aᶜ, (miss H A v).card) + h + 2 + min 2 (h-1) ≤ Fintype.card V)
    (i : Sym2 V) (hi : i ∈ inside H Aᶜ) : h - S.card ≤ (avail H A S f i).card := by
  let U := S.image f
  let M := i.toFinset
  let W := (Aᶜ \ M) \ U
  let g (v : V) := (miss H A v).card
  have ms : M ⊆ Aᶜ := (mem_filter.mp hi).2
  have mc : M.card ≤ 2 := twoEnds i
  have uc : U.card = S.card := card_image_iff.mpr fi
  have w : W.card + (U \ M).card + M.card ≥ Aᶜ.card := by
    have eq : W = (Aᶜ \ M) \ (U \ M) := by ext; simp [W]; tauto
    have z := le_card_sdiff (U \ M) (Aᶜ \ M)
    rw [card_sdiff_of_subset ms] at z
    rw [eq]; omega
  have wg := lower_sum W g 1 (by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    obtain ⟨u,hu,_⟩ := hit H A he (mem_sdiff.mp a).1 (fun t => b (blocked t))
    exact card_pos.mpr ⟨u,hu⟩)
  have wr := sum_le_sum_of_subset (f := g) (show W ⊆ Aᶜ \ M from sdiff_subset)
  have tot := sum_sdiff (f := g) ms
  let R := S.filter fun a => f a ∈ M
  have rc : R.card ≤ (U ∩ M).card := by
    refine card_le_card_of_injOn f ?_ (fi.mono (show (R : Set (Sym2 V)) ⊆ (S : Set (Sym2 V)) from
      fun _ h => (mem_filter.mp h).1))
    intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_inter.mpr ⟨mem_image_of_mem f ha,hb⟩
  have pc := card_le_card (inter_subset_right (s₁ := U) (s₂ := M))
  have pu := card_sdiff_add_card_inter U M
  have c : (R.biUnion Sym2.toFinset).card ≤ R.card * 2 := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := R) (fun a _ => twoEnds a)
  have d : (M.biUnion (miss H A)).card ≤ ∑ v ∈ M, g v := card_biUnion_le
  have l := le_card_sdiff (M.biUnion (miss H A)) A
  refine le_trans ?_ (le_card_sdiff (R.biUnion Sym2.toFinset) (A \ M.biUnion (miss H A)))
  have ca := card_compl A
  have ub := card_le_univ A
  change (∑ v ∈ Aᶜ, g v) + _ + _ + _ ≤ _ at room
  omega

omit [Fintype V] [DecidableRel H.Adj] in
private lemma merge {P Q : Finset (Finset V)} (p : H.IsTrianglePacking P)
    (q : H.IsTrianglePacking Q) (sep : ∀ a ∈ P, ∀ b ∈ Q, (a ∩ b).card ≤ 1) :
    H.IsTrianglePacking (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
  refine ⟨⟨?_,?_⟩,card_union_of_disjoint ?_⟩
  · intro a ha
    exact (mem_union.mp ha).elim (p.1 a) (q.1 a)
  · intro a ha b hb hn
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact p.2 ha hb hn
    · exact sep a ha b hb
    · rw [inter_comm]; exact sep b hb a ha
    exact q.2 ha hb hn
  · rw [Finset.disjoint_left]
    intro a ha hb
    have := sep a ha a hb
    rw [inter_self,(p.1 a ha).card_eq] at this
    omega

omit [Fintype V] [DecidableRel H.Adj] in
private lemma build {α : Type*} (S : Finset α) (t : α → Finset V)
    (ok : ∀ a ∈ S, H.IsNClique 3 (t a))
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (t a ∩ t b).card ≤ 1) :
    H.IsTrianglePacking (S.image t) ∧ (S.image t).card = S.card := by
  refine ⟨⟨?_,?_⟩,card_image_iff.mpr ?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ok i hi
  · intro a ha b hb hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact sep i hi j hj (fun e => hn (congrArg t e))
  intro i hi j hj eq
  by_contra hn
  have := sep i hi j hj hn
  rw [eq,inter_self,(ok j hj).card_eq] at this
  omega

private def tri (f : Sym2 V → V) (e : Sym2 V) := insert (f e) e.toFinset

omit [Fintype V] in
private lemma same {a b : Sym2 V} (hne : a ≠ b) : (a.toFinset ∩ b.toFinset).card ≤ 1 := by
  induction a using Sym2.ind with
  | h u v =>
    induction b using Sym2.ind with
    | h w z =>
      rw [ends,ends,card_le_one]
      simp only [mem_inter, mem_insert, mem_singleton] at *
      grind

private lemma oneSide (A : Finset V) {S : Finset (Sym2 V)} (sub : S ⊆ inside H A)
    {f : Sym2 V → V} (fi : Set.InjOn f S) (hf : ∀ e ∈ S, f e ∈ choices H Aᶜ e) :
    H.IsTrianglePacking (S.image (tri f)) ∧ (S.image (tri f)).card = S.card := by
  apply build
  · intro e he
    have h := sub he
    obtain ⟨_,adj⟩ := mem_filter.mp (hf e he)
    induction e using Sym2.ind with
    | h a b =>
      rw [ends] at adj
      unfold tri
      rw [ends]
      exact isNClique_three_triple (adj a (by simp)) (adj b (by simp)) ((ins H A _ _).mp h).1
  intro a ha b hb ne
  refine (card_le_card ?_).trans (same ne)
  have fa := mem_compl.mp (mem_filter.mp (hf a ha)).1
  have fb := mem_compl.mp (mem_filter.mp (hf b hb)).1
  have sa := (mem_filter.mp (sub ha)).2
  have sb := (mem_filter.mp (sub hb)).2
  have diff : f a ≠ f b := fun h => ne (fi ha hb h)
  intro x hx
  simp only [tri,mem_inter,mem_insert] at hx ⊢
  grind

private lemma both (A : Finset V) {S R : Finset (Sym2 V)} (sub : S ⊆ inside H A)
    {f g : Sym2 V → V} (fi : Set.InjOn f S) (hf : ∀ e ∈ S, f e ∈ choices H Aᶜ e)
    (rs : R ⊆ inside H Aᶜ) (gi : Set.InjOn g R) (hg : ∀ i ∈ R, g i ∈ avail H A S f i) :
    ∃ P, H.IsTrianglePacking P ∧ P.card = S.card + R.card := by
  have hy : ∀ i ∈ R, g i ∈ choices H Aᶜᶜ i := by
    rw [compl_compl]
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp (mem_sdiff.mp (hg i hi)).1
    refine mem_filter.mpr ⟨a,fun u hu => ?_⟩
    by_contra no
    exact b (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨a,fun h => no h.symm⟩⟩)
  obtain ⟨p,pc⟩ := oneSide H A sub fi hf
  obtain ⟨q,qc⟩ := oneSide H Aᶜ rs gi hy
  rw [← pc,← qc]
  refine ⟨_,merge H p q ?_⟩
  intro a ha b hb
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have dis : ∀ x ∈ e.toFinset, x ∉ i.toFinset :=
    fun x hx h => mem_compl.mp ((mem_filter.mp (rs hi)).2 h) ((mem_filter.mp (sub he)).2 hx)
  have avoid : f e ∈ i.toFinset → g i ∉ e.toFinset := fun h h' =>
    (mem_sdiff.mp (hg i hi)).2 (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,h⟩,h'⟩)
  rw [card_le_one]
  simp only [tri,mem_inter,mem_insert]
  grind

private lemma finish (A : Finset V) (hs : Stable H A) (F h : ℕ)
    (k : h ≤ (inside H A).card) (tot : h + F = (monoEdges H A).card)
    (hr : (∑ v ∈ Aᶜ, (miss H A v).card) < Aᶜ.card + (F+1)*F)
    (hy : (∑ v ∈ Aᶜ, (miss H A v).card) + 2*(inside H A).card <
      2*Aᶜ.card + 2*F + 2)
    (room : (∑ v ∈ Aᶜ, (miss H A v).card) + h + 2 + min 2 (h-1) ≤ Fintype.card V) :
    ∃ P, H.IsTrianglePacking P ∧ h ≤ P.card := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S,sub,f,fi,hf,c,block⟩ :=
    maximal (inside H A) (choices H Aᶜ) F (loss H A hs F hr hy)
  by_cases sh : h ≤ S.card
  · obtain ⟨p,pc⟩ := oneSide H A sub fi hf
    exact ⟨_,p,by omega⟩
  obtain ⟨e,he,hn⟩ := not_subset.mp (show ¬ inside H A ⊆ S from
    fun t => sh (k.trans (card_le_card t)))
  have count := part H A
  obtain ⟨R,rs,rc⟩ := exists_subset_card_eq (show h-S.card ≤ (inside H Aᶜ).card by omega)
  have cond : ∀ J ⊆ R, J.card ≤ (J.biUnion (avail H A S f)).card + 0 := by
    intro J hj
    rcases J.eq_empty_or_nonempty with eq|⟨i,hi⟩
    · simp [eq]
    have l := remaining H A S f fi e he (block e he hn) h (by omega) room i (rs (hj hi))
    have z := card_le_card (show avail H A S f i ⊆ J.biUnion (avail H A S f) from
      fun _ a => mem_biUnion.mpr ⟨i,hi,a⟩)
    have := card_le_card hj
    omega
  obtain ⟨B,br,g,gi,hg,bc⟩ := hall R (avail H A S f) 0 cond
  obtain ⟨P,p,pc⟩ := both H A sub fi hf (br.trans rs) gi hg
  exact ⟨P,p,by omega⟩

noncomputable def target (A : Finset V) := ((monoEdges H A).card+1)/2
noncomputable def holes (A : Finset V) :=
  A.card*Aᶜ.card - (H.edgeFinset.card - (monoEdges H A).card)

private lemma holeEq (A : Finset V) :
    holes H A = ∑ v ∈ Aᶜ, (miss H A v).card := by
  unfold holes
  have := cost H A
  have := cross H A
  omega

/-- Write b for the internal edge count of a cut, h = ⌈b/2⌉, k for the edges inside A, y for the
size of its complement and r for the missing crossing pairs. In a dense graph, if no vertex of A
improves the cut by switching sides, k ≥ h, r + 2k ≤ 2y + 2⌊b/2⌋ + 1 and r + h + 2 + min(2, h−1) ≤
n, then at least h edge-disjoint triangles can be packed. -/
theorem reservation (A : Finset V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (hs : Stable H A) (k : target H A ≤ (inside H A).card)
    (hy : holes H A + 2*(inside H A).card ≤ 2*Aᶜ.card + 2*((monoEdges H A).card/2) + 1)
    (hn : holes H A + target H A + 2 + min 2 (target H A - 1) ≤ Fintype.card V) :
    ∃ P, H.IsTrianglePacking P ∧ target H A ≤ P.card ∧ (monoEdges H A).card ≤ 2*P.card := by
  by_cases hz : target H A = 0
  · exact ⟨∅,isTrianglePacking_empty H,by omega,by unfold target at hz; omega⟩
  have c := cost H A
  have x := cross H A
  have size : A.card+Aᶜ.card = Fintype.card V := by
    rw [card_compl]; have := card_le_univ A; omega
  rw [holeEq] at hy hn
  have y : 0 < Aᶜ.card := by
    by_contra! no
    have z := Nat.eq_zero_of_le_zero no
    rw [z,mul_zero] at x
    have d := part H A
    have t : inside H Aᶜ = ∅ := by
      rw [card_eq_zero.mp z]; ext i; induction i using Sym2.ind; simp [ins]
    rw [t,card_empty] at d
    unfold target at *
    omega
  have hr := deficit _ _ _ (∑ v ∈ Aᶜ, (miss H A v).card) _ (monoEdges H A).card size
    (by omega) dense (by omega) y
  obtain ⟨P,p,pc⟩ := finish H A hs ((monoEdges H A).card/2) (target H A) k
    (by unfold target; omega) hr (by omega) hn
  exact ⟨P,p,pc,by unfold target at pc; omega⟩

/-- With the notation of reservation, the bounds r + 2h − 1 ≤ 2y and r + 2h + 1 ≤ n suffice for a
packing of at least h triangles when the graph is dense, A is stable and k ≥ h. -/
theorem local_hall_reservation (A : Finset V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (hs : Stable H A) (k : target H A ≤ (inside H A).card)
    (hy : holes H A + 2*target H A - 1 ≤ 2*Aᶜ.card)
    (hn : holes H A + 2*target H A + 1 ≤ Fintype.card V) :
    ∃ P, H.IsTrianglePacking P ∧ target H A ≤ P.card ∧ (monoEdges H A).card ≤ 2*P.card := by
  by_cases hz : target H A = 0
  · exact ⟨∅,isTrianglePacking_empty H,by omega,by unfold target at hz; omega⟩
  have := part H A
  exact reservation H A dense hs k (by unfold target at *; omega) (by omega)

/-- A cut satisfying the local Hall reservation hypotheses certifies DBTL. -/
theorem dbtl_of_local (A : Finset V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (hs : Stable H A) (k : target H A ≤ (inside H A).card)
    (hy : holes H A + 2*target H A - 1 ≤ 2*Aᶜ.card)
    (hn : holes H A + 2*target H A + 1 ≤ Fintype.card V) : SatisfiesDBTL H := by
  obtain ⟨P,p,_,pc⟩ := local_hall_reservation H A dense hs k hy hn
  exact ⟨A,P,p,pc⟩

noncomputable def Phase (A : Finset V) : Prop :=
  (Fintype.card V)^2/4 + 2*target H A + 1 ≤
    H.edgeFinset.card - (monoEdges H A).card + Fintype.card V

private lemma phaseLocal (A : Finset V)
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (hm : Minimum H A) (hp : Phase H A) (k : target H A ≤ (inside H A).card) :
    SatisfiesDBTL H := by
  have size : A.card+Aᶜ.card = Fintype.card V := by
    rw [card_compl]; have := card_le_univ A; omega
  have a : 4*(A.card*Aᶜ.card) ≤ (Fintype.card V)^2 := by
    rw [← size]; nlinarith [sq_nonneg ((A.card : ℤ)-Aᶜ.card)]
  have b : 4*(A.card*Aᶜ.card) + 4*Fintype.card V ≤ (Fintype.card V)^2 + 8*Aᶜ.card + 4 := by
    rw [← size]; nlinarith [sq_nonneg ((A.card : ℤ)-Aᶜ.card-2)]
  have := cost H A
  have := cross H A
  unfold Phase at hp
  obtain ⟨P,p,_,pc⟩ := local_hall_reservation H A dense (stable H A hm) k
    (by unfold holes; omega) (by unfold holes; omega)
  exact ⟨A,P,p,pc⟩

private lemma minimum : ∃ A, Minimum H A := by
  obtain ⟨A,_,h⟩ := exists_min_image univ (fun B => (monoEdges H B).card) univ_nonempty
  exact ⟨A,fun B => h B (mem_univ _)⟩

/-- A dense graph satisfies DBTL if some cut with b internal edges and c crossing edges has c + n ≥
⌊n²/4⌋ + 2⌈b/2⌉ + 1. -/
theorem dbtl_of_global_phase
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, Phase H A) : SatisfiesDBTL H := by
  obtain ⟨B,hb⟩ := w
  obtain ⟨A,hm⟩ := minimum H
  have le := hm B
  have hp : Phase H A := by unfold Phase target at *; omega
  by_cases k : target H A ≤ (inside H A).card
  · exact phaseLocal H A dense hm hp k
  have := part H A
  exact phaseLocal H Aᶜ dense (fun D => (flip H A).le.trans (hm D))
    (by unfold Phase target; rw [flip]; exact hp)
    (by unfold target at *; rw [flip]; omega)

private lemma floorId (n : ℕ) : 2*(n^2/4) = n.choose 2 + n/2 := by
  have := twice n
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with e|e
  · have : n^2 = 4*(n/2)^2 := by nlinarith
    omega
  · have : n^2 = 4*((n/2)^2+n/2)+1 := by nlinarith
    omega

private lemma line (n m b : ℕ) (hn : 7 ≤ n) (d : n.choose 2 < 2*m) (l : 3*b ≤ n) :
    n^2/4 + 2*((b+1)/2) + 1 ≤ m-b+n := by
  have := floorId n
  by_cases ex : b = 3 ∧ n = 9
  · obtain ⟨rfl,rfl⟩ := ex
    norm_num [Nat.choose_two_right] at *
    omega
  omega

/-- A dense graph satisfies DBTL if deleting at most ⌊n/3⌋ edges makes it bipartite. -/
theorem dbtl_of_n_ge_three_tau_bip
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 3*(monoEdges H A).card ≤ Fintype.card V) : SatisfiesDBTL H := by
  by_cases small : Fintype.card V ≤ 6
  · exact DBTLPrep.dbtl_of_card_le_six H small dense
  obtain ⟨A,l⟩ := w
  exact dbtl_of_global_phase H dense ⟨A,line _ _ _ (by omega) dense l⟩

/-- As a corollary, deleting at most ⌊n/4⌋ edges to make a dense graph bipartite suffices for DBTL.
-/
theorem dbtl_of_n_ge_four_tau_bip
    (dense : (Fintype.card V).choose 2 < 2*H.edgeFinset.card)
    (w : ∃ A, 4*(monoEdges H A).card ≤ Fintype.card V) : SatisfiesDBTL H := by
  obtain ⟨A,l⟩ := w
  exact dbtl_of_n_ge_three_tau_bip H dense ⟨A,by omega⟩

section Clique
omit [Fintype V]

private def Packs (S : Finset V) (n : ℕ) : Prop :=
  ∃ P, (⊤ : SimpleGraph V).IsTrianglePacking P ∧ n ≤ P.card ∧ ∀ t ∈ P, t ⊆ S

private lemma latin (A B C : Finset V) (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) (a : A.card ≤ C.card) (b : B.card ≤ C.card) (pos : 0 < C.card) :
    ∃ P, (⊤ : SimpleGraph V).IsTrianglePacking P ∧ P.card = A.card*B.card ∧
      ∀ t ∈ P, ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, t = {x,y,z} := by
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).toEmbedding.trans (Fin.castLEEmb a)
  let g := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).toEmbedding.trans (Fin.castLEEmb b)
  let k := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  have : NeZero C.card := ⟨pos.ne'⟩
  let z (x : ↥A) (y : ↥B) : ↥C := k (f x + g y)
  let t (i : ↥A × ↥B) : Finset V := {i.1.val,i.2.val,(z i.1 i.2).val}
  have ab' : ∀ (x : ↥A) (y : ↥B), x.val ≠ y.val := fun x y h =>
    Finset.disjoint_left.mp ab x.property (h.symm ▸ y.property)
  have ac' : ∀ (x : ↥A) (y : ↥C), x.val ≠ y.val := fun x y h =>
    Finset.disjoint_left.mp ac x.property (h.symm ▸ y.property)
  have bc' : ∀ (x : ↥B) (y : ↥C), x.val ≠ y.val := fun x y h =>
    Finset.disjoint_left.mp bc x.property (h.symm ▸ y.property)
  have ok : ∀ i ∈ univ, (⊤ : SimpleGraph V).IsNClique 3 (t i) := by
    rintro ⟨x,y⟩ _
    exact isNClique_three_triple (H := ⊤) (ab' x y) (ac' x (z x y)) (bc' y (z x y))
  have sep : ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → (t i ∩ t j).card ≤ 1 := by
    rintro ⟨x,y⟩ _ ⟨u,v⟩ _ ne
    have d1 : x.val = u.val → y.val ≠ v.val := fun h e =>
      ne (Prod.ext (Subtype.ext h) (Subtype.ext e))
    have d2 : x.val = u.val → (z x y).val ≠ (z u v).val := by
      intro h e
      have eq := k.injective (Subtype.ext e : z x y = z u v)
      rw [show x = u from Subtype.ext h] at eq
      exact d1 h (congrArg Subtype.val (g.injective (add_left_cancel eq)))
    have d3 : y.val = v.val → (z x y).val ≠ (z u v).val := by
      intro h e
      have eq := k.injective (Subtype.ext e : z x y = z u v)
      rw [show y = v from Subtype.ext h] at eq
      exact d1 (congrArg Subtype.val (f.injective (add_right_cancel eq))) h
    rw [card_le_one]
    simp only [t,mem_inter,mem_insert,mem_singleton]
    have h1 := ab' x v
    have h2 := ab' u y
    have h3 := ac' x (z u v)
    have h4 := ac' u (z x y)
    have h5 := bc' y (z u v)
    have h6 := bc' v (z x y)
    grind only
  obtain ⟨p,pc⟩ := build ⊤ univ t ok sep
  refine ⟨_,p,by simpa using pc,?_⟩
  intro i hi
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hi
  exact ⟨_,x.property,_,y.property,_,(z x y).property,rfl⟩

private lemma combine {S A B C D : Finset V} (sa : A ⊆ S) (sb : B ⊆ S) (sc : C ⊆ S)
    (sd : D ⊆ S) (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ad : Disjoint A D) (bd : Disjoint B D) (cd : Disjoint C D) (dc : D.card ≤ 1)
    (a : A.card ≤ C.card) (b : B.card ≤ C.card) (pos : 0 < C.card)
    {i j l : ℕ} (p : Packs (A ∪ D) i) (q : Packs (B ∪ D) j) (r : Packs (C ∪ D) l) :
    Packs S (A.card*B.card+i+j+l) := by
  obtain ⟨P,hp,pc,ps⟩ := p
  obtain ⟨Q,hq,qc,qs⟩ := q
  obtain ⟨R,hr,rc,rs⟩ := r
  obtain ⟨T,ht,tc,ts⟩ := latin A B C ab ac bc a b pos
  simp only [Finset.disjoint_left] at ab ac bc ad bd cd
  obtain ⟨pq,pqc⟩ := merge ⊤ hp hq (by
    intro x hx y hy
    refine (card_le_card ?_).trans dc
    have := ps x hx
    have := qs y hy
    grind)
  obtain ⟨pqr,pqrc⟩ := merge ⊤ pq hr (by
    intro x hx y hy
    refine (card_le_card ?_).trans dc
    have := rs y hy
    rcases mem_union.mp hx with hx|hx
    · have := ps x hx; grind
    have := qs x hx; grind)
  obtain ⟨all,c⟩ := merge ⊤ ht pqr (by
    intro x hx y hy
    obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := ts x hx
    rw [card_le_one]
    simp only [mem_inter,mem_insert,mem_singleton]
    simp only [mem_union] at hy
    rcases hy with (hy|hy)|hy
    · have := ps y hy; grind
    · have := qs y hy; grind
    have := rs y hy; grind)
  refine ⟨_,all,by omega,?_⟩
  intro x hx
  simp only [mem_union] at hx
  rcases hx with hx|((hx|hx)|hx)
  · obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := ts x hx
    simp [insert_subset_iff,sa hu,sb hv,sc hw]
  · exact (ps x hx).trans (union_subset sa sd)
  · exact (qs x hx).trans (union_subset sb sd)
  exact (rs x hx).trans (union_subset sc sd)

private def goal (n : ℕ) := if n = 4 ∨ n = 5 then n^2/8-1 else n^2/8

private lemma recBound (k e d : ℕ) (hk : 1 ≤ k)
    (ed : e+d ≤ 1) :
    goal (k+2*(k+e)+d) ≤ k*(k+e)+goal (k+d)+goal (k+e+d)+goal (k+e+d) := by
  rcases (show e = 0 ∧ d = 0 ∨ e = 0 ∧ d = 1 ∨ e = 1 ∧ d = 0 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    by_cases small : k ≤ 5
    · interval_cases k <;> decide
    unfold goal
    split_ifs <;> try omega
    simp only [add_zero]
    have lower (x : ℕ) : x^2 ≤ 8*(x^2/8)+7 := by omega
    have upper (x : ℕ) : 8*(x^2/8) ≤ x^2 := by omega
    first
    | nlinarith [lower k, lower (k+1), upper (k+2*k)]
    | nlinarith [lower k, lower (k+1), upper (k+2*k+1)]
    | nlinarith [lower k, lower (k+1), upper (k+2*(k+1))]

/-- Split into k, k+e, k+e vertices. When d = 1 the remaining vertex
can be used in each recursive packing since the parts then meet only there. -/
private lemma recurse (S : Finset V) (k e d : ℕ) (hk : 1 ≤ k) (ed : e+d ≤ 1)
    (size : S.card = k+2*(k+e)+d)
    (ih : ∀ U : Finset V, U.card < S.card → Packs U (goal U.card)) : Packs S (goal S.card) := by
  obtain ⟨D,sd,dc⟩ := exists_subset_card_eq (show d ≤ S.card by omega)
  have t := card_sdiff_add_card_eq_card sd
  obtain ⟨A,aa,ca⟩ := exists_subset_card_eq (show k ≤ (S \ D).card by omega)
  have u := card_sdiff_add_card_eq_card aa
  obtain ⟨B,bb,cb⟩ := exists_subset_card_eq (show k+e ≤ ((S \ D) \ A).card by omega)
  let C := ((S \ D) \ A) \ B
  have cc : C.card = k+e := by unfold C; rw [card_sdiff_of_subset bb]; omega
  have sa : A ⊆ S := aa.trans sdiff_subset
  have sb : B ⊆ S := bb.trans (sdiff_subset.trans sdiff_subset)
  have sc : C ⊆ S := sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have ab : Disjoint A B := Finset.disjoint_sdiff.mono_right bb
  have ac : Disjoint A C := Finset.disjoint_sdiff.mono_right sdiff_subset
  have bc : Disjoint B C := Finset.disjoint_sdiff
  have ad : Disjoint A D := (Finset.disjoint_sdiff.mono_right aa).symm
  have bd : Disjoint B D := (Finset.disjoint_sdiff.mono_right (bb.trans sdiff_subset)).symm
  have cd : Disjoint C D :=
    (Finset.disjoint_sdiff.mono_right (sdiff_subset.trans sdiff_subset)).symm
  have p := ih (A ∪ D) (by rw [card_union_of_disjoint ad]; omega)
  have q := ih (B ∪ D) (by rw [card_union_of_disjoint bd]; omega)
  have r := ih (C ∪ D) (by rw [card_union_of_disjoint cd]; omega)
  obtain ⟨P,hP,c,sub⟩ := combine sa sb sc sd ab ac bc ad bd cd
    (by omega) (by omega) (by omega) (by omega) p q r
  rw [card_union_of_disjoint ad,card_union_of_disjoint bd,card_union_of_disjoint cd,
    ca,cb,cc,dc] at c
  exact ⟨_,hP,by rw [size]; exact (recBound k e d hk ed).trans c,sub⟩

private lemma full (S : Finset V) : Packs S (goal S.card) := by
  induction S using (measure (fun U : Finset V => U.card)).wf.induction with
  | h S ih =>
    by_cases small : S.card < 3
    · have z : goal S.card = 0 := by
        generalize S.card = n at *
        interval_cases n <;> decide
      exact ⟨∅,isTrianglePacking_empty _,by simp [z],by simp⟩
    let k := S.card/3
    have hk : 1 ≤ k := by unfold k; omega
    rcases (show S.card = 3*k ∨ S.card = 3*k+1 ∨ S.card = 3*k+2 by unfold k; omega) with h|h|h
    · exact recurse S k 0 0 hk (by decide) (by omega) ih
    · exact recurse S k 0 1 hk (by decide) (by omega) ih
    exact recurse S k 1 0 hk (by decide) (by omega) ih

end Clique

private lemma deletion {P : Finset (Finset V)} (p : (⊤ : SimpleGraph V).IsTrianglePacking P) :
    ∃ Q, H.IsTrianglePacking Q ∧
      P.card ≤ Q.card + ((Fintype.card V).choose 2 - H.edgeFinset.card) := by
  classical
  let Q := P.filter (H.IsNClique 3)
  let R := P \ Q
  let D := (⊤ : SimpleGraph V).edgeFinset \ H.edgeFinset
  have bad : ∀ t : ↥R, ∃ e ∈ D, e.toFinset ⊆ t.val := by
    intro t
    obtain ⟨a,b⟩ := mem_sdiff.mp t.property
    by_contra! h
    apply b
    refine mem_filter.mpr ⟨a,?_,(p.1 _ a).card_eq⟩
    intro u hu v hv ne
    by_contra no
    apply h s(u,v)
    · exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr ne,fun he => no (mem_edgeFinset.mp he)⟩
    rw [ends,insert_subset_iff,singleton_subset_iff]
    exact ⟨hu,hv⟩
  choose f hf sub using bad
  have bound : R.attach.card ≤ D.card := by
    refine card_le_card_of_injOn f (fun t _ => hf t) ?_
    intro t _ u _ eq
    by_contra ne
    have le := p.2 (mem_sdiff.mp t.property).1 (mem_sdiff.mp u.property).1
      (fun h => ne (Subtype.ext h))
    have z := (card_le_card (subset_inter (sub t)
      (show (f t).toFinset ⊆ u.val by rw [eq]; exact sub u))).trans le
    have mem := (mem_sdiff.mp (hf t)).1
    generalize f t = e at mem z
    induction e using Sym2.ind with
    | h a b =>
      have ab : a ≠ b := mem_edgeFinset.mp mem
      rw [ends,card_pair ab] at z
      omega
  unfold D at bound
  rw [card_attach,card_sdiff_of_subset (edgeFinset_mono (le_top : H ≤ ⊤)),
    card_edgeFinset_top_eq_card_choose_two] at bound
  have qs : Q ⊆ P := filter_subset _ _
  have c : R.card + Q.card = P.card := card_sdiff_add_card_eq_card qs
  exact ⟨Q,⟨fun _ h => (mem_filter.mp h).2,fun _ h _ k => p.2 (qs h) (qs k)⟩,by omega⟩

/-- If n ≥ 6 and D pairs are missing, there is a packing of at least ⌊n²/8⌋ − D edge-disjoint
triangles. -/
theorem packing_after_deletion (hn : 6 ≤ Fintype.card V) :
    ∃ P, H.IsTrianglePacking P ∧ (Fintype.card V)^2/8 ≤
      P.card + ((Fintype.card V).choose 2 - H.edgeFinset.card) := by
  obtain ⟨P,hp,c,_⟩ := full (univ : Finset V)
  rw [card_univ,goal,ite_eq_right (by omega)] at c
  obtain ⟨Q,q,cq⟩ := deletion H hp
  exact ⟨Q,q,c.trans cq⟩

/-- For n ≥ 6 and x + y = n, a graph with D missing pairs has a triangle packing of size at least
⌊xy/2⌋ − D. -/
theorem packing_of_side_sizes (hn : 6 ≤ Fintype.card V) (x y : ℕ)
    (size : x+y = Fintype.card V) :
    ∃ P, H.IsTrianglePacking P ∧
      x*y/2 - ((Fintype.card V).choose 2 - H.edgeFinset.card) ≤ P.card := by
  obtain ⟨P,p,c⟩ := packing_after_deletion H hn
  have : 4*(x*y) ≤ (Fintype.card V)^2 := by rw [← size]; nlinarith [sq_nonneg ((x:ℤ)-y)]
  exact ⟨P,p,by omega⟩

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

def Near : Prop :=
  2*((Fintype.card V).choose 2 - H.edgeFinset.card) +
    ((Fintype.card V)^2/4)%2 ≤ Fintype.card V/2

/-- A graph on n ≥ 6 vertices satisfies DBTL when at most ⌊n/4⌋ edges of the complete graph are
missing. -/
theorem dbtl_of_near_clique (hn : 6 ≤ Fintype.card V) (hd : Near H) : SatisfiesDBTL H := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show Fintype.card V/2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
  obtain ⟨P,p,c⟩ := packing_after_deletion H hn
  have sub : monoEdges H A ⊆ monoEdges ⊤ A := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      simp only [monoEdges,mem_monoEdges_mk_iff]
      exact fun ⟨h,a⟩ => ⟨h.ne,a⟩
  have ub := cost ⊤ A
  rw [balanced A ha,card_edgeFinset_top_eq_card_choose_two] at ub
  have := floorId (Fintype.card V)
  unfold Near at hd
  refine ⟨A,P,p,(card_le_card sub).trans ?_⟩
  omega

omit [DecidableEq V] in
private lemma edgeMem (a b : V) : s(a,b) ∈ H.edgeFinset ↔ H.Adj a b :=
  mem_edgeFinset.trans (mem_edgeSet H)

private lemma cutSub (A : Finset V) : cutEdges H A ⊆ H.edgeFinset := filter_subset _ _

private lemma keep (A : Finset V) (sub : cutEdges ⊤ A ⊆ H.edgeFinset) :
    cutEdges ⊤ A ⊆ cutEdges H A :=
  fun _ h => mem_filter.mpr ⟨sub h,(mem_filter.mp h).2⟩

private lemma topCount (eq : H = ⊤) : H.edgeFinset.card = (Fintype.card V).choose 2 := by
  subst H
  rename_i dec
  have h : dec = Top.adjDecidable V := Subsingleton.elim _ _
  subst dec
  exact card_edgeFinset_top_eq_card_choose_two

private lemma realize (S : Finset (Sym2 V)) (hs : S ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.edgeFinset = S := by
  classical
  refine ⟨fromEdgeSet S, inferInstance, ?_⟩
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeMem,fromEdgeSet_adj]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_edgeFinset.mp (hs h)⟩⟩

/-- A dense 12-vertex graph with 39 edges has a maximum cut with three internal edges and satisfies
the global phase criterion. -/
theorem phase_witness :
    ∃ G : SimpleGraph (Fin 12), ∃ _ : DecidableRel G.Adj, ∃ A,
      G.edgeFinset.card = 39 ∧ (monoEdges G A).card = 3 ∧ Minimum G A ∧
      Nat.choose 12 2 < 2*G.edgeFinset.card ∧ 16*G.edgeFinset.card < 7*12^2 ∧
      Phase G A ∧ 3*(monoEdges G A).card ≤ 12 ∧ SatisfiesDBTL G := by
  obtain ⟨A,_,a⟩ := exists_subset_card_eq
    (show 6 ≤ (univ : Finset (Fin 12)).card by simp)
  have h : (cutEdges ⊤ A).card = 36 := by
    rw [balanced A (by simp [a]), Fintype.card_fin]; decide
  obtain ⟨S,sub,ss,c⟩ := exists_subsuperset_card_eq
    (show cutEdges ⊤ A ⊆ (⊤ : SimpleGraph (Fin 12)).edgeFinset from cutSub ⊤ A)
    (show (cutEdges ⊤ A).card ≤ 39 by omega)
    (by rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]; decide)
  obtain ⟨G,dec,eq⟩ := realize S ss
  have m : G.edgeFinset.card = 39 := by rw [eq,c]
  have low : 36 ≤ (cutEdges G A).card := by
    rw [← h]
    apply card_le_card
    exact keep G A (by rw [eq]; exact sub)
  have ub (B : Finset (Fin 12)) : 3 ≤ (monoEdges G B).card := by
    have s : B.card+Bᶜ.card = 12 := by
      have := card_le_univ B
      simp only [card_compl,Fintype.card_fin] at *
      omega
    have cap : B.card*Bᶜ.card ≤ 36 := by nlinarith [sq_nonneg ((B.card:ℤ)-6)]
    have := cost G B
    have := cross G B
    omega
  have z := cost G A
  have b : (monoEdges G A).card = 3 := by have := ub A; omega
  have d : Nat.choose 12 2 < 2*G.edgeFinset.card := by rw [m]; decide
  have ph : Phase G A := by unfold Phase target; rw [m,b,Fintype.card_fin]; decide
  exact ⟨G,dec,A,m,b,fun B => b.le.trans (ub B),d,by omega,ph,by omega,
    dbtl_of_global_phase G (by rw [Fintype.card_fin]; exact d) ⟨A,ph⟩⟩

/-- For each of the nine listed orders and every deficit d from 1 through ⌊n/4⌋, some dense graph
missing exactly d pairs satisfies the near-complete criterion. -/
theorem near_witness (n d : ℕ) (ord : n ∈ ({12,13,14,18,19,20,25,26,32} : Finset ℕ))
    (lo : 1 ≤ d) (hi : d ≤ n/4) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      G ≠ ⊤ ∧ G.edgeFinset.card + d = n.choose 2 ∧ n.choose 2 < 2*G.edgeFinset.card ∧
      Near G ∧ SatisfiesDBTL G := by
  have ar : 6 ≤ n ∧ 2*d < n.choose 2 ∧ 2*d + (n^2/4)%2 ≤ n/2 := by
    simp only [mem_insert,mem_singleton] at ord
    rcases ord with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Nat.choose_two_right] at * <;> omega
  obtain ⟨S,ss,c⟩ := exists_subset_card_eq
    (show n.choose 2-d ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card by
      rw [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]; omega)
  obtain ⟨G,dec,eq⟩ := realize S ss
  have m : G.edgeFinset.card = n.choose 2-d := by rw [eq,c]
  have ne : G ≠ ⊤ := by
    intro e
    rw [topCount G e,Fintype.card_fin] at m
    omega
  have near : Near G := by unfold Near; rw [Fintype.card_fin]; omega
  exact ⟨G,dec,ne,by omega,by omega,near,dbtl_of_near_clique G (by simpa using ar.1) near⟩

/- The reduction ranges over dense auxiliary graphs on K.
Each wrapper leaves only the complementary cases as an input. -/
/-- Tuza’s inequality follows for the split partition if every dense auxiliary graph on its clique
part failing the global phase criterion satisfies DBTL. -/
theorem split_graph_tuza_of_global_phase (K : Finset V)
    (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, Phase G A) → SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, Phase G A
  · exact dbtl_of_global_phase G d h
  exact rest G dense h

/-- Tuza’s inequality follows for the split partition if every dense auxiliary graph on its clique
part failing the condition that three times the bipartite deletion number is at most the clique size
satisfies DBTL. -/
theorem split_graph_tuza_of_n_ge_three_tau_bip (K : Finset V)
    (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (∃ A, 3*(monoEdges G A).card ≤ K.card) → SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  have d : (Fintype.card ↥K).choose 2 < 2*G.edgeFinset.card := by simpa using dense
  by_cases h : ∃ A, 3*(monoEdges G A).card ≤ K.card
  · exact dbtl_of_n_ge_three_tau_bip G d (by simpa using h)
  exact rest G dense h

/-- Tuza’s inequality follows for the split partition if every dense auxiliary graph on its clique
part failing the near-complete criterion for orders at least six satisfies DBTL. -/
theorem split_graph_tuza_of_near_clique (K : Finset V)
    (hc : H.IsClique (K : Set V)) (hi : H.IsIndepSet (K : Set V)ᶜ)
    (rest : ∀ G : SimpleGraph ↥K, ∀ [DecidableRel G.Adj],
      K.card.choose 2 < 2*G.edgeFinset.card → ¬ (6 ≤ K.card ∧ Near G) → SatisfiesDBTL G)
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2*k) := by
  apply DBTLPrep.split_graph_tuza_of_dbtl H K hc hi _ k hk
  intro G dec dense
  by_cases h : 6 ≤ K.card ∧ Near G
  · exact dbtl_of_near_clique G (by simpa using h.1) h.2
  exact rest G dense h

end Erdos167.OpenGap
