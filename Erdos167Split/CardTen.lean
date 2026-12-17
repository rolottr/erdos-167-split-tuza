import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep
import Erdos167Split.IntegralPrep
import Erdos167Split.CardSeven
import Erdos167Split.CardNine
import Erdos167Split.CardTen.Cert0
import Erdos167Split.CardTen.Cert1
import Erdos167Split.CardTen.Cert2
import Erdos167Split.CardTen.Cert3
import Erdos167Split.CardTen.Cert4
import Erdos167Split.CardTen.Cert5
import Erdos167Split.CardTen.Cert6
import Erdos167Split.CardTen.Cert7
import Erdos167Split.CardTen.Cert8
import Erdos167Split.CardTen.Cert9
import Erdos167Split.CardTen.Cert10
import Erdos167Split.CardTen.Cert11
import Erdos167Split.CardTen.Cert12
import Erdos167Split.CardTen.Cert13
import Erdos167Split.CardTen.Cert14
import Erdos167Split.CardTen.Cert15
import Erdos167Split.CardTen.Cert16
import Erdos167Split.CardTen.Cert17
import Erdos167Split.CardTen.Cert18
import Erdos167Split.CardTen.Cert19

/-!
# Split graphs with clique part of size at most ten

The four main theorems prove DBTL at order ten, extend it to smaller orders and
apply the split-graph reduction in finite-set and set form. The kernel checks a
missing-edge certificate with 12,559 states and 164,397 edge tests. Reserve
packings allow a distinct missing pair to account for each lost triangle.

The remaining declarations give boundary, equality, sparse and complete-graph examples.
-/

open SimpleGraph hiding edge
namespace Erdos167.CardTen
open Cert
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

private theorem flipPos : ∀ i j : I, pos i j = pos j i := by decide +kernel

private def lo (x : ℕ) := digit (9876543210876543210765432106543210543210432103210210100 / 10^x)
private def hi (x : ℕ) := digit (9876543210999999999888888887777777666666555554444333221 / 10^x)

private theorem decodePos : ∀ i j : I, i ≤ j → lo (pos i j) = i ∧ hi (pos i j) = j :=
  by decide +kernel

private theorem upperBit : ∀ i j : I, i < j → upper.testBit (pos i j) = true :=
  by decide +kernel

omit [Fintype V] [DecidableEq V] in
private theorem decode (f : I ≃ V) (i j : I) :
    s(f (lo (pos i j)), f (hi (pos i j))) = s(f i, f j) := by
  rcases le_total i j with l|l
  · rw [(decodePos i j l).1, (decodePos i j l).2]
  rw [flipPos, (decodePos j i l).1, (decodePos j i l).2, Sym2.eq_swap]

private def Avoid (f : I ≃ V) (m : ℕ) :=
  ∀ i j, H.Adj (f i) (f j) → m.testBit (pos i j) = false

private def Alternative (k : ℕ) : Prop :=
  (∃ A, (H.edgeFinset \ cutEdges H A).card ≤ 2*k-2) ∨ k ≤ trianglePackingNumber H

-- The only bit lost on intersecting m with m-1 is its lowest set bit.
private theorem higher {m i j : ℕ} (h : i < j) (hi : m.testBit i) :
    (m-1).testBit j = m.testBit j := by
  induction i generalizing m j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (m-1)/2 = m/2 by
        simp only [Nat.testBit_zero, decide_eq_true_eq] at hi
        omega]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      rw [Nat.testBit_succ] at hi
      rcases show (m-1)/2 = m/2 ∨ (m-1)/2 = m/2-1 by omega with e|e
      · rw [e]
      · rw [e, ih (by omega) hi]

private theorem cover {n m : ℕ} (h : small n m) :
    ∃ R : Finset ℕ, R.card ≤ n ∧ ∀ i, m.testBit i → i ∈ R := by
  induction n generalizing m with
  | zero =>
    simp only [small, beq_iff_eq] at h
    exact ⟨∅, by simp [h]⟩
  | succ n ih =>
    obtain ⟨R,c,r⟩ := ih (m := m &&& (m-1)) h
    by_cases ex : ∃ i, m.testBit i = true
    · let i := Nat.find ex
      refine ⟨insert i R, (Finset.card_insert_le _ _).trans (by omega), fun j hj ↦ ?_⟩
      rcases (show i ≤ j from Nat.find_min' ex hj).eq_or_lt with e|l
      · simp [e]
      exact Finset.mem_insert_of_mem (r j (by
        rw [Nat.testBit_and, higher l (Nat.find_spec ex), hj]; rfl))
    exact ⟨∅, by simp, fun j hj ↦ (ex ⟨j,hj⟩).elim⟩

private theorem rowBit {i j : I} {a n : ℕ} (l : j.val < n) (lt : i < j)
    (h : a.testBit i.val = a.testBit j.val) :
    (rows a n).testBit (base j.val+i.val) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows, Nat.testBit_or, Bool.or_eq_true]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|e
    · right
      have b : (1023 : ℕ).testBit i.val = true := by
        rw [show 1023 = 2^10-1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true i.isLt
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, decide_eq_true (by omega),
        Bool.true_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        decide_eq_true (show i.val < j.val from lt)]
      cases hj : a.testBit j.val <;> simp [Nat.testBit_xor, b, h, hj]
    exact Or.inl (ih e)

private theorem cutBound (f : I ≃ V) (m a n : ℕ) (hm : Avoid H f m)
    (hc : small n (mono a &&& (upper ^^^ m))) :
    (H.edgeFinset \ cutEdges H ((Finset.univ.filter fun i : I ↦ a.testBit i.val).image f)).card ≤ n := by
  obtain ⟨R,c,r⟩ := cover hc
  let A := Finset.univ.filter fun i : I ↦ a.testBit i.val
  let g := fun x : ℕ ↦ s(f (lo x), f (hi x))
  refine le_trans ?_ ((Finset.card_image_le (s := R) (f := g)).trans c)
  have aux (i j : I) (l : i < j) (adj : H.Adj (f i) (f j)) (he : i ∈ A ↔ j ∈ A) :
      s(f i, f j) ∈ R.image g := by
    refine Finset.mem_image.mpr ⟨pos i j,r _ ?_,decode f i j⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have e : pos i j = base j.val+i.val := by
      have lt : i.val < j.val := l
      simp [pos, lt.ne, min_eq_left lt.le, max_eq_right lt.le]
    rw [Nat.testBit_and, mono, Nat.testBit_xor, upperBit i j l, hm i j adj, e,
      rowBit j.isLt l (Bool.eq_iff_iff.mpr he)]
    rfl
  apply Finset.card_le_card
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

private theorem triMem (i j k x y : I) (hx : x = i ∨ x = j ∨ x = k)
    (hy : y = i ∨ y = j ∨ y = k) (ne : x ≠ y) : (tri i j k).testBit (pos x y) := by
  simp only [tri, edge, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | solve | simp | rw [flipPos x y]; simp

private def Have (f : I ≃ V) (m : ℕ) :=
  ∀ i j, m.testBit (pos i j) → H.Adj (f i) (f j)

-- A failed triangle consumes one exception. Clearing its three bits
-- makes this exception unavailable to every subsequent triangle.
omit [DecidableRel H.Adj] [Fintype V] in
private theorem packWithLoss (f : I ≃ V) {n m w : ℕ} (bad : Finset (Sym2 V))
    (hm : ∀ i j, m.testBit (pos i j) → H.Adj (f i) (f j) ∨ s(f i,f j) ∈ bad)
    (hc : checkPack n m w) :
    ∃ T, H.IsTrianglePacking T ∧ n ≤ T.card + bad.card ∧
      ∀ t ∈ T, ∀ x y : I, f x ∈ t → f y ∈ t → x ≠ y → m.testBit (pos x y) := by
  induction n generalizing m w bad with
  | zero => exact ⟨∅, isTrianglePacking_empty H, by simp⟩
  | succ n ih =>
    let i := digit w
    let j := digit (w/10)
    let k := digit (w/100)
    let b := tri i j k
    let s : Finset V := {f i, f j, f k}
    rw [checkPack, Bool.and_eq_true, beq_iff_eq] at hc
    have sub : m &&& b = b := hc.1
    have subBit (p : ℕ) (h : b.testBit p) : m.testBit p := by
      have e := congrArg (fun z : ℕ ↦ z.testBit p) sub
      simpa [Nat.testBit_and, h] using e
    have remBit (p : ℕ) (h : (m ^^^ b).testBit p) :
        m.testBit p = true ∧ b.testBit p = false := by
      rw [Nat.testBit_xor] at h
      cases hb : b.testBit p
      · simpa [hb] using h
      simp [hb, subBit p hb] at h
    by_cases ok : Have H f b
    · obtain ⟨T,ht,c,r⟩ := ih (m := m ^^^ b) bad
        (fun x y h ↦ hm x y (remBit _ h).1) hc.2
      have cl : H.IsNClique 3 s := by
        apply isNClique_three_triple <;> apply ok <;>
          simp [b, tri, edge, Nat.testBit_or, Nat.testBit_two_pow]
      have used (x y : I) (hx : f x ∈ s) (hy : f y ∈ s) (ne : x ≠ y) :
          b.testBit (pos x y) := by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, f.injective.eq_iff] at hx hy
        exact triMem i j k x y hx hy ne
      have sep (t) (h : t ∈ T) : (s ∩ t).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu v hv
        obtain ⟨x,rfl⟩ := f.surjective u
        obtain ⟨y,rfl⟩ := f.surjective v
        rw [Finset.mem_inter] at hu hv
        by_contra ne
        have d := mt (congrArg f) ne
        have z := (remBit _ (r t h x y hu.2 hv.2 d)).2
        rw [used x y hu.1 hv.1 d] at z
        contradiction
      have fresh : s ∉ T := by
        intro h
        have l := sep s h
        rw [Finset.inter_self, cl.card_eq] at l
        omega
      refine ⟨insert s T, ⟨?_,?_⟩, by rw [Finset.card_insert_of_notMem fresh]; omega, ?_⟩
      · intro t h
        rcases Finset.mem_insert.mp h with rfl|ht'
        · exact cl
        exact ht.1 _ ht'
      · intro a ha d hd ne
        rcases Finset.mem_insert.mp ha with e|ha <;> rcases Finset.mem_insert.mp hd with g|hd
        · exact (ne (e.trans g.symm)).elim
        · rw [e]; exact sep d hd
        · rw [g, Finset.inter_comm]; exact sep a ha
        exact ht.2 ha hd ne
      · intro t h x y hx hy ne
        rcases Finset.mem_insert.mp h with rfl|h
        · exact subBit _ (used x y hx hy ne)
        exact (remBit _ (r _ h x y hx hy ne)).1
    unfold Have at ok
    push Not at ok
    obtain ⟨x,y,hb,miss⟩ := ok
    have mem := (hm x y (subBit _ hb)).resolve_left miss
    have rest (i j : I) (h : (m ^^^ b).testBit (pos i j)) :
        H.Adj (f i) (f j) ∨ s(f i,f j) ∈ bad.erase s(f x,f y) := by
      refine (hm i j (remBit _ h).1).imp_right fun hh ↦ Finset.mem_erase.mpr ⟨?_,hh⟩
      intro e
      simp only [Sym2.eq_iff, f.injective.eq_iff] at e
      have z := (remBit _ h).2
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [hb] at z
      rw [flipPos] at z
      simp [hb] at z
    obtain ⟨T,ht,c,r⟩ := ih _ rest hc.2
    rw [Finset.card_erase_of_mem mem] at c
    have := Finset.card_pos.mpr ⟨_,mem⟩
    exact ⟨T,ht,by omega, fun t h i j a d ne ↦ (remBit _ (r t h i j a d ne)).1⟩

private theorem reserveSound (f : I ≃ V) (hd : 22 < H.edgeFinset.card)
    {k m q w : ℕ} (hm : Avoid H f m) (h : reserveLeaf k m q w) :
    k ≤ trianglePackingNumber H := by
  apply reserveLeaf_sound h
  intro b n hs hp
  obtain ⟨R,c,r⟩ := cover hs
  let g := fun x : ℕ ↦ s(f (lo x), f (hi x))
  let pool := R.image g
  have mem (i j : I) (h : (avail m).testBit (pos i j)) : s(f i,f j) ∈ pool :=
    Finset.mem_image.mpr ⟨_, r _ h, decode f i j⟩
  have sub : H.edgeFinset ⊆ pool := by
    intro e he
    cases e using Sym2.ind with
    | h u v =>
      obtain ⟨i,rfl⟩ := f.surjective u
      obtain ⟨j,rfl⟩ := f.surjective v
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have u : upper.testBit (pos i j) := by
        rcases lt_or_gt_of_ne (show i ≠ j from fun e ↦ he.ne (congrArg f e)) with l|l
        · exact upperBit i j l
        rw [flipPos]; exact upperBit j i l
      apply mem
      simp [avail, Nat.testBit_and, Nat.testBit_xor, u, hm i j he]
  obtain ⟨T,ht,hn,_⟩ := packWithLoss H f (pool \ H.edgeFinset)
    (fun i j t ↦ or_iff_not_imp_left.mpr fun e ↦
      Finset.mem_sdiff.mpr ⟨mem i j t, by simpa using e⟩) hp
  rw [Finset.card_sdiff_of_subset sub] at hn
  have hsub := Finset.card_le_card sub
  have l : pool.card ≤ b := Finset.card_image_le.trans c
  have := card_le_trianglePackingNumber ht
  omega

private theorem posEq {i j x y : I} (h : pos i j = pos x y) :
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  rw [← Sym2.eq_iff]
  refine (decode (Equiv.refl I) i j).symm.trans ?_
  rw [h]
  exact decode (Equiv.refl I) x y

omit [DecidableRel H.Adj] [DecidableEq V] [Fintype V] in
private theorem forbid (f : I ≃ V) (m : ℕ) (x y : I) (hm : Avoid H f m)
    (hn : ¬ H.Adj (f x) (f y)) : Avoid H f (m ||| edge x y) := by
  intro i j h
  have ne : pos x y ≠ pos i j := by
    intro e
    rcases posEq e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hn h
    · exact hn h.symm
  simp [Nat.testBit_or, hm i j h, edge, ne]

private theorem mapBit (p : I → I) (i j : I) {n w : ℕ}
    (h : (mask id n w).testBit (pos i j)) :
    (mask p n w).testBit (pos (p i) (p j)) := by
  induction n generalizing w with
  | zero => simp [mask] at h
  | succ n ih =>
    rw [mask] at h ⊢
    split <;> rename_i hh
    · simp [hh] at h
    rw [ite_eq_right hh] at h
    simp only [edge, id_eq, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h ⊢
    rcases h with e|e
    · left
      rcases posEq e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact flipPos _ _
    exact Or.inr (ih e)

private theorem leftInv {p q n : ℕ} (h : inverse p q n) (i : I) (l : i.val < n) :
    perm q (perm p i) = i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [inverse, Bool.and_eq_true, beq_iff_eq] at h
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|e
    · rw [show digit i.val = i by ext; simp [digit, Nat.mod_eq_of_lt i.isLt]] at h
      exact Fin.ext h.1
    exact ih h.2 e

private def Valid (k : ℕ) (table : Table) (idx : ℕ) :=
  ∀ f : I ≃ V, Avoid H f (mask id 22 (state table idx)) → Alternative H k


private theorem jumpSound {k : ℕ} {table : Table} {idx m z : ℕ}
    (hd : 22 < H.edgeFinset.card)
    (prev : ∀ j < idx, Valid H k table j) (f : I ≃ V) (hm : Avoid H f m)
    (h : jump k table idx m z) : Alternative H k := by
  unfold jump at h
  split at h
  · exact Or.inl ⟨_, cutBound H f m z _ hm h⟩
  split at h
  · have c := cutBound H f m 0 22 hm h
    have e : cutEdges H ∅ = ∅ := by
      ext x
      cases x using Sym2.ind
      simp [mem_cutEdges_mk_iff]
    simp only [Nat.zero_testBit, Bool.false_eq_true, Finset.filter_false,
      Finset.image_empty, e, Finset.sdiff_empty] at c
    omega
  split at h
  · exact Or.inr (reserveSound H f hd hm h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  let p := perm (z / 16384)
  have inj : Function.Injective p :=
    Function.LeftInverse.injective (fun i ↦ leftInv h.1.2 i i.isLt)
  let g := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).2 ⟨inj,rfl⟩)
  apply prev _ h.1.1 (g.trans f)
  intro i j adj
  by_contra! e
  have b := mapBit p i j (Bool.eq_true_of_not_eq_false e)
  have a := congrArg (fun x : ℕ ↦ x.testBit (pos (p i) (p j))) h.2
  rw [Nat.testBit_and, hm (p i) (p j) adj] at a
  exact Bool.false_ne_true (a.trans b)

private theorem edgesSound {k : ℕ} {table : Table} {idx m w n r known : ℕ}
    (hd : 22 < H.edgeFinset.card)
    (prev : ∀ j < idx, Valid H k table j) (f : I ≃ V) (hm : Avoid H f m)
    (hp : Have H f known) (h : checkEdges k table idx m w n r known) : Alternative H k := by
  induction n generalizing r known with
  | zero =>
    obtain ⟨_,ht,c,_⟩ := packWithLoss H f ∅ (fun i j h ↦ Or.inl (hp i j h)) (show checkPack k known w from h)
    rw [Finset.card_empty, Nat.add_zero] at c
    exact Or.inr (c.trans (card_le_trianglePackingNumber ht))
  | succ n ih =>
    rw [checkEdges, Bool.and_eq_true] at h
    let x := digit r
    let y := digit (r/10)
    by_cases a : H.Adj (f x) (f y)
    · refine ih ?_ h.2
      intro i j b
      rw [Nat.testBit_or, Bool.or_eq_true, edge, Nat.testBit_two_pow, decide_eq_true_eq] at b
      rcases b with b|b
      · exact hp i j b
      rcases posEq b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a
      exact a.symm
    exact jumpSound H hd prev f (forbid H f m x y hm a) h.1


private theorem finish {k : ℕ} {table : Table} {idx : ℕ} (f : I ≃ V)
    (hd : 22 < H.edgeFinset.card) (b : Block k table 0 (idx+1))
    (h : state table idx = 0) : Alternative H k := by
  have valid (j : ℕ) (l : j < idx+1) : Valid H k table j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain ⟨w, hw⟩ := b j (Nat.zero_le _) l
      exact fun g hm ↦ edgesSound H hd (fun i e ↦ ih i e (e.trans l)) g hm
        (fun i j a ↦ by simp at a) hw
  apply valid idx (Nat.lt_succ_self _) f
  rw [h]
  intro i j _
  rw [show mask id 22 0 = 0 by decide +kernel, Nat.zero_testBit]

-- BEGIN LEVELS
private theorem level3 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 3 :=
  finish H (idx := 1823) f hd
    (join (join (join (join (join (join (join b3_10
    b3_20)
    (join b3_30
    (join b3_40
    b3_50)))
    (join (join b3_60
    (join b3_70
    b3_80))
    (join b3_90
    (join b3_100
    b3_110))))
    (join (join (join b3_120
    b3_130)
    (join b3_140
    (join b3_150
    b3_160)))
    (join (join b3_170
    (join b3_180
    b3_190))
    (join b3_200
    (join b3_210
    b3_220)))))
    (join (join (join (join b3_230
    b3_240)
    (join b3_250
    (join b3_260
    b3_270)))
    (join (join b3_280
    (join b3_290
    b3_300))
    (join b3_310
    (join b3_320
    b3_330))))
    (join (join (join b3_340
    (join b3_350
    b3_360))
    (join b3_370
    (join b3_380
    b3_390)))
    (join (join b3_400
    (join b3_410
    b3_420))
    (join b3_430
    (join b3_440
    b3_450))))))
    (join (join (join (join (join b3_460
    b3_470)
    (join b3_480
    (join b3_490
    b3_500)))
    (join (join b3_510
    (join b3_520
    b3_530))
    (join b3_540
    (join b3_550
    b3_560))))
    (join (join (join b3_570
    (join b3_580
    b3_590))
    (join b3_600
    (join b3_610
    b3_620)))
    (join (join b3_630
    (join b3_640
    b3_650))
    (join b3_660
    (join b3_670
    b3_680)))))
    (join (join (join (join b3_690
    b3_700)
    (join b3_710
    (join b3_720
    b3_730)))
    (join (join b3_740
    (join b3_750
    b3_760))
    (join b3_770
    (join b3_780
    b3_790))))
    (join (join (join b3_800
    (join b3_810
    b3_820))
    (join b3_830
    (join b3_840
    b3_850)))
    (join (join b3_860
    (join b3_870
    b3_880))
    (join b3_890
    (join b3_900
    b3_910)))))))
    (join (join (join (join (join (join b3_920
    b3_930)
    (join b3_940
    (join b3_950
    b3_960)))
    (join (join b3_970
    (join b3_980
    b3_990))
    (join b3_1000
    (join b3_1010
    b3_1020))))
    (join (join (join b3_1030
    (join b3_1040
    b3_1050))
    (join b3_1060
    (join b3_1070
    b3_1080)))
    (join (join b3_1090
    (join b3_1100
    b3_1110))
    (join b3_1120
    (join b3_1130
    b3_1140)))))
    (join (join (join (join b3_1150
    b3_1160)
    (join b3_1170
    (join b3_1180
    b3_1190)))
    (join (join b3_1200
    (join b3_1210
    b3_1220))
    (join b3_1230
    (join b3_1240
    b3_1250))))
    (join (join (join b3_1260
    (join b3_1270
    b3_1280))
    (join b3_1290
    (join b3_1300
    b3_1310)))
    (join (join b3_1320
    (join b3_1330
    b3_1340))
    (join b3_1350
    (join b3_1360
    b3_1370))))))
    (join (join (join (join (join b3_1380
    b3_1390)
    (join b3_1400
    (join b3_1410
    b3_1420)))
    (join (join b3_1430
    (join b3_1440
    b3_1450))
    (join b3_1460
    (join b3_1470
    b3_1480))))
    (join (join (join b3_1490
    (join b3_1500
    b3_1510))
    (join b3_1520
    (join b3_1530
    b3_1540)))
    (join (join b3_1550
    (join b3_1560
    b3_1570))
    (join b3_1580
    (join b3_1590
    b3_1600)))))
    (join (join (join (join b3_1610
    b3_1620)
    (join b3_1630
    (join b3_1640
    b3_1650)))
    (join (join b3_1660
    (join b3_1670
    b3_1680))
    (join b3_1690
    (join b3_1700
    b3_1710))))
    (join (join (join b3_1720
    (join b3_1730
    b3_1740))
    (join b3_1750
    (join b3_1760
    b3_1770)))
    (join (join b3_1780
    (join b3_1790
    b3_1800))
    (join b3_1810
    (join b3_1820
    b3_1824)))))))) (by decide +kernel)

private theorem level4 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 4 :=
  finish H (idx := 6024) f hd
    (join (join (join (join (join (join (join (join (join b4_8
    b4_16)
    (join b4_24
    (join b4_32
    b4_40)))
    (join (join b4_48
    (join b4_56
    b4_64))
    (join b4_72
    (join b4_80
    b4_88))))
    (join (join (join b4_96
    (join b4_104
    b4_112))
    (join b4_120
    (join b4_128
    b4_136)))
    (join (join b4_144
    (join b4_152
    b4_160))
    (join b4_168
    (join b4_176
    b4_184)))))
    (join (join (join (join b4_192
    (join b4_200
    b4_208))
    (join b4_216
    (join b4_224
    b4_232)))
    (join (join b4_240
    (join b4_248
    b4_256))
    (join b4_264
    (join b4_272
    b4_280))))
    (join (join (join b4_288
    (join b4_296
    b4_304))
    (join b4_312
    (join b4_320
    b4_328)))
    (join (join b4_336
    (join b4_344
    b4_352))
    (join b4_360
    (join b4_368
    b4_376))))))
    (join (join (join (join (join b4_384
    b4_392)
    (join b4_400
    (join b4_408
    b4_416)))
    (join (join b4_424
    (join b4_432
    b4_440))
    (join b4_448
    (join b4_456
    b4_464))))
    (join (join (join b4_472
    (join b4_480
    b4_488))
    (join b4_496
    (join b4_504
    b4_512)))
    (join (join b4_520
    (join b4_528
    b4_536))
    (join b4_544
    (join b4_552
    b4_560)))))
    (join (join (join (join b4_568
    (join b4_576
    b4_584))
    (join b4_592
    (join b4_600
    b4_608)))
    (join (join b4_616
    (join b4_624
    b4_632))
    (join b4_640
    (join b4_648
    b4_656))))
    (join (join (join b4_664
    (join b4_672
    b4_680))
    (join b4_688
    (join b4_696
    b4_704)))
    (join (join b4_712
    (join b4_720
    b4_728))
    (join b4_736
    (join b4_744
    b4_752)))))))
    (join (join (join (join (join (join b4_760
    b4_768)
    (join b4_776
    (join b4_784
    b4_792)))
    (join (join b4_800
    (join b4_808
    b4_816))
    (join b4_824
    (join b4_832
    b4_840))))
    (join (join (join b4_848
    (join b4_856
    b4_864))
    (join b4_872
    (join b4_880
    b4_888)))
    (join (join b4_896
    (join b4_904
    b4_912))
    (join b4_920
    (join b4_928
    b4_936)))))
    (join (join (join (join b4_944
    (join b4_952
    b4_960))
    (join b4_968
    (join b4_976
    b4_984)))
    (join (join b4_992
    (join b4_1000
    b4_1008))
    (join b4_1016
    (join b4_1024
    b4_1032))))
    (join (join (join b4_1040
    (join b4_1048
    b4_1056))
    (join b4_1064
    (join b4_1072
    b4_1080)))
    (join (join b4_1088
    (join b4_1096
    b4_1104))
    (join b4_1112
    (join b4_1120
    b4_1128))))))
    (join (join (join (join (join b4_1136
    b4_1144)
    (join b4_1152
    (join b4_1160
    b4_1168)))
    (join (join b4_1176
    (join b4_1184
    b4_1192))
    (join b4_1200
    (join b4_1208
    b4_1216))))
    (join (join (join b4_1224
    (join b4_1232
    b4_1240))
    (join b4_1248
    (join b4_1256
    b4_1264)))
    (join (join b4_1272
    (join b4_1280
    b4_1288))
    (join b4_1296
    (join b4_1304
    b4_1312)))))
    (join (join (join (join b4_1320
    (join b4_1328
    b4_1336))
    (join b4_1344
    (join b4_1352
    b4_1360)))
    (join (join b4_1368
    (join b4_1376
    b4_1384))
    (join b4_1392
    (join b4_1400
    b4_1408))))
    (join (join (join b4_1416
    (join b4_1424
    b4_1432))
    (join b4_1440
    (join b4_1448
    b4_1456)))
    (join (join b4_1464
    (join b4_1472
    b4_1480))
    (join b4_1488
    (join b4_1496
    b4_1504))))))))
    (join (join (join (join (join (join (join b4_1512
    b4_1520)
    (join b4_1528
    (join b4_1536
    b4_1544)))
    (join (join b4_1552
    (join b4_1560
    b4_1568))
    (join b4_1576
    (join b4_1584
    b4_1592))))
    (join (join (join b4_1600
    (join b4_1608
    b4_1616))
    (join b4_1624
    (join b4_1632
    b4_1640)))
    (join (join b4_1648
    (join b4_1656
    b4_1664))
    (join b4_1672
    (join b4_1680
    b4_1688)))))
    (join (join (join (join b4_1696
    (join b4_1704
    b4_1712))
    (join b4_1720
    (join b4_1728
    b4_1736)))
    (join (join b4_1744
    (join b4_1752
    b4_1760))
    (join b4_1768
    (join b4_1776
    b4_1784))))
    (join (join (join b4_1792
    (join b4_1800
    b4_1808))
    (join b4_1816
    (join b4_1824
    b4_1832)))
    (join (join b4_1840
    (join b4_1848
    b4_1856))
    (join b4_1864
    (join b4_1872
    b4_1880))))))
    (join (join (join (join (join b4_1888
    b4_1896)
    (join b4_1904
    (join b4_1912
    b4_1920)))
    (join (join b4_1928
    (join b4_1936
    b4_1944))
    (join b4_1952
    (join b4_1960
    b4_1968))))
    (join (join (join b4_1976
    (join b4_1984
    b4_1992))
    (join b4_2000
    (join b4_2008
    b4_2016)))
    (join (join b4_2024
    (join b4_2032
    b4_2040))
    (join b4_2048
    (join b4_2056
    b4_2064)))))
    (join (join (join (join b4_2072
    (join b4_2080
    b4_2088))
    (join b4_2096
    (join b4_2104
    b4_2112)))
    (join (join b4_2120
    (join b4_2128
    b4_2136))
    (join b4_2144
    (join b4_2152
    b4_2160))))
    (join (join (join b4_2168
    (join b4_2176
    b4_2184))
    (join b4_2192
    (join b4_2200
    b4_2208)))
    (join (join b4_2216
    (join b4_2224
    b4_2232))
    (join b4_2240
    (join b4_2248
    b4_2256)))))))
    (join (join (join (join (join (join b4_2264
    b4_2272)
    (join b4_2280
    (join b4_2288
    b4_2296)))
    (join (join b4_2304
    (join b4_2312
    b4_2320))
    (join b4_2328
    (join b4_2336
    b4_2344))))
    (join (join (join b4_2352
    (join b4_2360
    b4_2368))
    (join b4_2376
    (join b4_2384
    b4_2392)))
    (join (join b4_2400
    (join b4_2408
    b4_2416))
    (join b4_2424
    (join b4_2432
    b4_2440)))))
    (join (join (join (join b4_2448
    (join b4_2456
    b4_2464))
    (join b4_2472
    (join b4_2480
    b4_2488)))
    (join (join b4_2496
    (join b4_2504
    b4_2512))
    (join b4_2520
    (join b4_2528
    b4_2536))))
    (join (join (join b4_2544
    (join b4_2552
    b4_2560))
    (join b4_2568
    (join b4_2576
    b4_2584)))
    (join (join b4_2592
    (join b4_2600
    b4_2608))
    (join b4_2616
    (join b4_2624
    b4_2632))))))
    (join (join (join (join (join b4_2640
    (join b4_2648
    b4_2656))
    (join b4_2664
    (join b4_2672
    b4_2680)))
    (join (join b4_2688
    (join b4_2696
    b4_2704))
    (join b4_2712
    (join b4_2720
    b4_2728))))
    (join (join (join b4_2736
    (join b4_2744
    b4_2752))
    (join b4_2760
    (join b4_2768
    b4_2776)))
    (join (join b4_2784
    (join b4_2792
    b4_2800))
    (join b4_2808
    (join b4_2816
    b4_2824)))))
    (join (join (join (join b4_2832
    (join b4_2840
    b4_2848))
    (join b4_2856
    (join b4_2864
    b4_2872)))
    (join (join b4_2880
    (join b4_2888
    b4_2896))
    (join b4_2904
    (join b4_2912
    b4_2920))))
    (join (join (join b4_2928
    (join b4_2936
    b4_2944))
    (join b4_2952
    (join b4_2960
    b4_2968)))
    (join (join b4_2976
    (join b4_2984
    b4_2992))
    (join b4_3000
    (join b4_3008
    b4_3016)))))))))
    (join (join (join (join (join (join (join (join b4_3024
    b4_3032)
    (join b4_3040
    (join b4_3048
    b4_3056)))
    (join (join b4_3064
    (join b4_3072
    b4_3080))
    (join b4_3088
    (join b4_3096
    b4_3104))))
    (join (join (join b4_3112
    (join b4_3120
    b4_3128))
    (join b4_3136
    (join b4_3144
    b4_3152)))
    (join (join b4_3160
    (join b4_3168
    b4_3176))
    (join b4_3184
    (join b4_3192
    b4_3200)))))
    (join (join (join (join b4_3208
    (join b4_3216
    b4_3224))
    (join b4_3232
    (join b4_3240
    b4_3248)))
    (join (join b4_3256
    (join b4_3264
    b4_3272))
    (join b4_3280
    (join b4_3288
    b4_3296))))
    (join (join (join b4_3304
    (join b4_3312
    b4_3320))
    (join b4_3328
    (join b4_3336
    b4_3344)))
    (join (join b4_3352
    (join b4_3360
    b4_3368))
    (join b4_3376
    (join b4_3384
    b4_3392))))))
    (join (join (join (join (join b4_3400
    b4_3408)
    (join b4_3416
    (join b4_3424
    b4_3432)))
    (join (join b4_3440
    (join b4_3448
    b4_3456))
    (join b4_3464
    (join b4_3472
    b4_3480))))
    (join (join (join b4_3488
    (join b4_3496
    b4_3504))
    (join b4_3512
    (join b4_3520
    b4_3528)))
    (join (join b4_3536
    (join b4_3544
    b4_3552))
    (join b4_3560
    (join b4_3568
    b4_3576)))))
    (join (join (join (join b4_3584
    (join b4_3592
    b4_3600))
    (join b4_3608
    (join b4_3616
    b4_3624)))
    (join (join b4_3632
    (join b4_3640
    b4_3648))
    (join b4_3656
    (join b4_3664
    b4_3672))))
    (join (join (join b4_3680
    (join b4_3688
    b4_3696))
    (join b4_3704
    (join b4_3712
    b4_3720)))
    (join (join b4_3728
    (join b4_3736
    b4_3744))
    (join b4_3752
    (join b4_3760
    b4_3768)))))))
    (join (join (join (join (join (join b4_3776
    b4_3784)
    (join b4_3792
    (join b4_3800
    b4_3808)))
    (join (join b4_3816
    (join b4_3824
    b4_3832))
    (join b4_3840
    (join b4_3848
    b4_3856))))
    (join (join (join b4_3864
    (join b4_3872
    b4_3880))
    (join b4_3888
    (join b4_3896
    b4_3904)))
    (join (join b4_3912
    (join b4_3920
    b4_3928))
    (join b4_3936
    (join b4_3944
    b4_3952)))))
    (join (join (join (join b4_3960
    (join b4_3968
    b4_3976))
    (join b4_3984
    (join b4_3992
    b4_4000)))
    (join (join b4_4008
    (join b4_4016
    b4_4024))
    (join b4_4032
    (join b4_4040
    b4_4048))))
    (join (join (join b4_4056
    (join b4_4064
    b4_4072))
    (join b4_4080
    (join b4_4088
    b4_4096)))
    (join (join b4_4104
    (join b4_4112
    b4_4120))
    (join b4_4128
    (join b4_4136
    b4_4144))))))
    (join (join (join (join (join b4_4152
    b4_4160)
    (join b4_4168
    (join b4_4176
    b4_4184)))
    (join (join b4_4192
    (join b4_4200
    b4_4208))
    (join b4_4216
    (join b4_4224
    b4_4232))))
    (join (join (join b4_4240
    (join b4_4248
    b4_4256))
    (join b4_4264
    (join b4_4272
    b4_4280)))
    (join (join b4_4288
    (join b4_4296
    b4_4304))
    (join b4_4312
    (join b4_4320
    b4_4328)))))
    (join (join (join (join b4_4336
    (join b4_4344
    b4_4352))
    (join b4_4360
    (join b4_4368
    b4_4376)))
    (join (join b4_4384
    (join b4_4392
    b4_4400))
    (join b4_4408
    (join b4_4416
    b4_4424))))
    (join (join (join b4_4432
    (join b4_4440
    b4_4448))
    (join b4_4456
    (join b4_4464
    b4_4472)))
    (join (join b4_4480
    (join b4_4488
    b4_4496))
    (join b4_4504
    (join b4_4512
    b4_4520))))))))
    (join (join (join (join (join (join (join b4_4528
    b4_4536)
    (join b4_4544
    (join b4_4552
    b4_4560)))
    (join (join b4_4568
    (join b4_4576
    b4_4584))
    (join b4_4592
    (join b4_4600
    b4_4608))))
    (join (join (join b4_4616
    (join b4_4624
    b4_4632))
    (join b4_4640
    (join b4_4648
    b4_4656)))
    (join (join b4_4664
    (join b4_4672
    b4_4680))
    (join b4_4688
    (join b4_4696
    b4_4704)))))
    (join (join (join (join b4_4712
    (join b4_4720
    b4_4728))
    (join b4_4736
    (join b4_4744
    b4_4752)))
    (join (join b4_4760
    (join b4_4768
    b4_4776))
    (join b4_4784
    (join b4_4792
    b4_4800))))
    (join (join (join b4_4808
    (join b4_4816
    b4_4824))
    (join b4_4832
    (join b4_4840
    b4_4848)))
    (join (join b4_4856
    (join b4_4864
    b4_4872))
    (join b4_4880
    (join b4_4888
    b4_4896))))))
    (join (join (join (join (join b4_4904
    b4_4912)
    (join b4_4920
    (join b4_4928
    b4_4936)))
    (join (join b4_4944
    (join b4_4952
    b4_4960))
    (join b4_4968
    (join b4_4976
    b4_4984))))
    (join (join (join b4_4992
    (join b4_5000
    b4_5008))
    (join b4_5016
    (join b4_5024
    b4_5032)))
    (join (join b4_5040
    (join b4_5048
    b4_5056))
    (join b4_5064
    (join b4_5072
    b4_5080)))))
    (join (join (join (join b4_5088
    (join b4_5096
    b4_5104))
    (join b4_5112
    (join b4_5120
    b4_5128)))
    (join (join b4_5136
    (join b4_5144
    b4_5152))
    (join b4_5160
    (join b4_5168
    b4_5176))))
    (join (join (join b4_5184
    (join b4_5192
    b4_5200))
    (join b4_5208
    (join b4_5216
    b4_5224)))
    (join (join b4_5232
    (join b4_5240
    b4_5248))
    (join b4_5256
    (join b4_5264
    b4_5272)))))))
    (join (join (join (join (join (join b4_5280
    b4_5288)
    (join b4_5296
    (join b4_5304
    b4_5312)))
    (join (join b4_5320
    (join b4_5328
    b4_5336))
    (join b4_5344
    (join b4_5352
    b4_5360))))
    (join (join (join b4_5368
    (join b4_5376
    b4_5384))
    (join b4_5392
    (join b4_5400
    b4_5408)))
    (join (join b4_5416
    (join b4_5424
    b4_5432))
    (join b4_5440
    (join b4_5448
    b4_5456)))))
    (join (join (join (join b4_5464
    (join b4_5472
    b4_5480))
    (join b4_5488
    (join b4_5496
    b4_5504)))
    (join (join b4_5512
    (join b4_5520
    b4_5528))
    (join b4_5536
    (join b4_5544
    b4_5552))))
    (join (join (join b4_5560
    (join b4_5568
    b4_5576))
    (join b4_5584
    (join b4_5592
    b4_5600)))
    (join (join b4_5608
    (join b4_5616
    b4_5624))
    (join b4_5632
    (join b4_5640
    b4_5648))))))
    (join (join (join (join (join b4_5656
    (join b4_5664
    b4_5672))
    (join b4_5680
    (join b4_5688
    b4_5696)))
    (join (join b4_5704
    (join b4_5712
    b4_5720))
    (join b4_5728
    (join b4_5736
    b4_5744))))
    (join (join (join b4_5752
    (join b4_5760
    b4_5768))
    (join b4_5776
    (join b4_5784
    b4_5792)))
    (join (join b4_5800
    (join b4_5808
    b4_5816))
    (join b4_5824
    (join b4_5832
    b4_5840)))))
    (join (join (join (join b4_5848
    (join b4_5856
    b4_5864))
    (join b4_5872
    (join b4_5880
    b4_5888)))
    (join (join b4_5896
    (join b4_5904
    b4_5912))
    (join b4_5920
    (join b4_5928
    b4_5936))))
    (join (join (join b4_5944
    (join b4_5952
    b4_5960))
    (join b4_5968
    (join b4_5976
    b4_5984)))
    (join (join b4_5992
    (join b4_6000
    b4_6008))
    (join b4_6016
    (join b4_6024
    b4_6025)))))))))) (by decide +kernel)

private theorem level5 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 5 :=
  finish H (idx := 3337) f hd
    (join (join (join (join (join (join (join (join (join b5_6
    b5_12)
    (join b5_18
    b5_24))
    (join (join b5_30
    b5_36)
    (join b5_42
    b5_48)))
    (join (join (join b5_54
    b5_60)
    (join b5_66
    b5_72))
    (join (join b5_78
    b5_84)
    (join b5_90
    (join b5_96
    b5_102)))))
    (join (join (join (join b5_108
    b5_114)
    (join b5_120
    b5_126))
    (join (join b5_132
    b5_138)
    (join b5_144
    b5_150)))
    (join (join (join b5_156
    b5_162)
    (join b5_168
    b5_174))
    (join (join b5_180
    b5_186)
    (join b5_192
    (join b5_198
    b5_204))))))
    (join (join (join (join (join b5_210
    b5_216)
    (join b5_222
    b5_228))
    (join (join b5_234
    b5_240)
    (join b5_246
    b5_252)))
    (join (join (join b5_258
    b5_264)
    (join b5_270
    b5_276))
    (join (join b5_282
    b5_288)
    (join b5_294
    (join b5_300
    b5_306)))))
    (join (join (join (join b5_312
    b5_318)
    (join b5_324
    b5_330))
    (join (join b5_336
    b5_342)
    (join b5_348
    (join b5_354
    b5_360))))
    (join (join (join b5_366
    b5_372)
    (join b5_378
    b5_384))
    (join (join b5_390
    b5_396)
    (join b5_402
    (join b5_408
    b5_414)))))))
    (join (join (join (join (join (join b5_420
    b5_426)
    (join b5_432
    b5_438))
    (join (join b5_444
    b5_450)
    (join b5_456
    b5_462)))
    (join (join (join b5_468
    b5_474)
    (join b5_480
    b5_486))
    (join (join b5_492
    b5_498)
    (join b5_504
    (join b5_510
    b5_516)))))
    (join (join (join (join b5_522
    b5_528)
    (join b5_534
    b5_540))
    (join (join b5_546
    b5_552)
    (join b5_558
    (join b5_564
    b5_570))))
    (join (join (join b5_576
    b5_582)
    (join b5_588
    b5_594))
    (join (join b5_600
    b5_606)
    (join b5_612
    (join b5_618
    b5_624))))))
    (join (join (join (join (join b5_630
    b5_636)
    (join b5_642
    b5_648))
    (join (join b5_654
    b5_660)
    (join b5_666
    b5_672)))
    (join (join (join b5_678
    b5_684)
    (join b5_690
    b5_696))
    (join (join b5_702
    b5_708)
    (join b5_714
    (join b5_720
    b5_726)))))
    (join (join (join (join b5_732
    b5_738)
    (join b5_744
    b5_750))
    (join (join b5_756
    b5_762)
    (join b5_768
    (join b5_774
    b5_780))))
    (join (join (join b5_786
    b5_792)
    (join b5_798
    b5_804))
    (join (join b5_810
    b5_816)
    (join b5_822
    (join b5_828
    b5_834))))))))
    (join (join (join (join (join (join (join b5_840
    b5_846)
    (join b5_852
    b5_858))
    (join (join b5_864
    b5_870)
    (join b5_876
    b5_882)))
    (join (join (join b5_888
    b5_894)
    (join b5_900
    b5_906))
    (join (join b5_912
    b5_918)
    (join b5_924
    (join b5_930
    b5_936)))))
    (join (join (join (join b5_942
    b5_948)
    (join b5_954
    b5_960))
    (join (join b5_966
    b5_972)
    (join b5_978
    b5_984)))
    (join (join (join b5_990
    b5_996)
    (join b5_1002
    b5_1008))
    (join (join b5_1014
    b5_1020)
    (join b5_1026
    (join b5_1032
    b5_1038))))))
    (join (join (join (join (join b5_1044
    b5_1050)
    (join b5_1056
    b5_1062))
    (join (join b5_1068
    b5_1074)
    (join b5_1080
    b5_1086)))
    (join (join (join b5_1092
    b5_1098)
    (join b5_1104
    b5_1110))
    (join (join b5_1116
    b5_1122)
    (join b5_1128
    (join b5_1134
    b5_1140)))))
    (join (join (join (join b5_1146
    b5_1152)
    (join b5_1158
    b5_1164))
    (join (join b5_1170
    b5_1176)
    (join b5_1182
    (join b5_1188
    b5_1194))))
    (join (join (join b5_1200
    b5_1206)
    (join b5_1212
    b5_1218))
    (join (join b5_1224
    b5_1230)
    (join b5_1236
    (join b5_1242
    b5_1248)))))))
    (join (join (join (join (join (join b5_1254
    b5_1260)
    (join b5_1266
    b5_1272))
    (join (join b5_1278
    b5_1284)
    (join b5_1290
    b5_1296)))
    (join (join (join b5_1302
    b5_1308)
    (join b5_1314
    b5_1320))
    (join (join b5_1326
    b5_1332)
    (join b5_1338
    (join b5_1344
    b5_1350)))))
    (join (join (join (join b5_1356
    b5_1362)
    (join b5_1368
    b5_1374))
    (join (join b5_1380
    b5_1386)
    (join b5_1392
    (join b5_1398
    b5_1404))))
    (join (join (join b5_1410
    b5_1416)
    (join b5_1422
    b5_1428))
    (join (join b5_1434
    b5_1440)
    (join b5_1446
    (join b5_1452
    b5_1458))))))
    (join (join (join (join (join b5_1464
    b5_1470)
    (join b5_1476
    b5_1482))
    (join (join b5_1488
    b5_1494)
    (join b5_1500
    b5_1506)))
    (join (join (join b5_1512
    b5_1518)
    (join b5_1524
    b5_1530))
    (join (join b5_1536
    b5_1542)
    (join b5_1548
    (join b5_1554
    b5_1560)))))
    (join (join (join (join b5_1566
    b5_1572)
    (join b5_1578
    b5_1584))
    (join (join b5_1590
    b5_1596)
    (join b5_1602
    (join b5_1608
    b5_1614))))
    (join (join (join b5_1620
    b5_1626)
    (join b5_1632
    b5_1638))
    (join (join b5_1644
    b5_1650)
    (join b5_1656
    (join b5_1662
    b5_1668)))))))))
    (join (join (join (join (join (join (join (join b5_1674
    b5_1680)
    (join b5_1686
    b5_1692))
    (join (join b5_1698
    b5_1704)
    (join b5_1710
    b5_1716)))
    (join (join (join b5_1722
    b5_1728)
    (join b5_1734
    b5_1740))
    (join (join b5_1746
    b5_1752)
    (join b5_1758
    (join b5_1764
    b5_1770)))))
    (join (join (join (join b5_1776
    b5_1782)
    (join b5_1788
    b5_1794))
    (join (join b5_1800
    b5_1806)
    (join b5_1812
    b5_1818)))
    (join (join (join b5_1824
    b5_1830)
    (join b5_1836
    b5_1842))
    (join (join b5_1848
    b5_1854)
    (join b5_1860
    (join b5_1866
    b5_1872))))))
    (join (join (join (join (join b5_1878
    b5_1884)
    (join b5_1890
    b5_1896))
    (join (join b5_1902
    b5_1908)
    (join b5_1914
    b5_1920)))
    (join (join (join b5_1926
    b5_1932)
    (join b5_1938
    b5_1944))
    (join (join b5_1950
    b5_1956)
    (join b5_1962
    (join b5_1968
    b5_1974)))))
    (join (join (join (join b5_1980
    b5_1986)
    (join b5_1992
    b5_1998))
    (join (join b5_2004
    b5_2010)
    (join b5_2016
    (join b5_2022
    b5_2028))))
    (join (join (join b5_2034
    b5_2040)
    (join b5_2046
    b5_2052))
    (join (join b5_2058
    b5_2064)
    (join b5_2070
    (join b5_2076
    b5_2082)))))))
    (join (join (join (join (join (join b5_2088
    b5_2094)
    (join b5_2100
    b5_2106))
    (join (join b5_2112
    b5_2118)
    (join b5_2124
    b5_2130)))
    (join (join (join b5_2136
    b5_2142)
    (join b5_2148
    b5_2154))
    (join (join b5_2160
    b5_2166)
    (join b5_2172
    (join b5_2178
    b5_2184)))))
    (join (join (join (join b5_2190
    b5_2196)
    (join b5_2202
    b5_2208))
    (join (join b5_2214
    b5_2220)
    (join b5_2226
    (join b5_2232
    b5_2238))))
    (join (join (join b5_2244
    b5_2250)
    (join b5_2256
    b5_2262))
    (join (join b5_2268
    b5_2274)
    (join b5_2280
    (join b5_2286
    b5_2292))))))
    (join (join (join (join (join b5_2298
    b5_2304)
    (join b5_2310
    b5_2316))
    (join (join b5_2322
    b5_2328)
    (join b5_2334
    b5_2340)))
    (join (join (join b5_2346
    b5_2352)
    (join b5_2358
    b5_2364))
    (join (join b5_2370
    b5_2376)
    (join b5_2382
    (join b5_2388
    b5_2394)))))
    (join (join (join (join b5_2400
    b5_2406)
    (join b5_2412
    b5_2418))
    (join (join b5_2424
    b5_2430)
    (join b5_2436
    (join b5_2442
    b5_2448))))
    (join (join (join b5_2454
    b5_2460)
    (join b5_2466
    b5_2472))
    (join (join b5_2478
    b5_2484)
    (join b5_2490
    (join b5_2496
    b5_2502))))))))
    (join (join (join (join (join (join (join b5_2508
    b5_2514)
    (join b5_2520
    b5_2526))
    (join (join b5_2532
    b5_2538)
    (join b5_2544
    b5_2550)))
    (join (join (join b5_2556
    b5_2562)
    (join b5_2568
    b5_2574))
    (join (join b5_2580
    b5_2586)
    (join b5_2592
    (join b5_2598
    b5_2604)))))
    (join (join (join (join b5_2610
    b5_2616)
    (join b5_2622
    b5_2628))
    (join (join b5_2634
    b5_2640)
    (join b5_2646
    (join b5_2652
    b5_2658))))
    (join (join (join b5_2664
    b5_2670)
    (join b5_2676
    b5_2682))
    (join (join b5_2688
    b5_2694)
    (join b5_2700
    (join b5_2706
    b5_2712))))))
    (join (join (join (join (join b5_2718
    b5_2724)
    (join b5_2730
    b5_2736))
    (join (join b5_2742
    b5_2748)
    (join b5_2754
    b5_2760)))
    (join (join (join b5_2766
    b5_2772)
    (join b5_2778
    b5_2784))
    (join (join b5_2790
    b5_2796)
    (join b5_2802
    (join b5_2808
    b5_2814)))))
    (join (join (join (join b5_2820
    b5_2826)
    (join b5_2832
    b5_2838))
    (join (join b5_2844
    b5_2850)
    (join b5_2856
    (join b5_2862
    b5_2868))))
    (join (join (join b5_2874
    b5_2880)
    (join b5_2886
    b5_2892))
    (join (join b5_2898
    b5_2904)
    (join b5_2910
    (join b5_2916
    b5_2922)))))))
    (join (join (join (join (join (join b5_2928
    b5_2934)
    (join b5_2940
    b5_2946))
    (join (join b5_2952
    b5_2958)
    (join b5_2964
    b5_2970)))
    (join (join (join b5_2976
    b5_2982)
    (join b5_2988
    b5_2994))
    (join (join b5_3000
    b5_3006)
    (join b5_3012
    (join b5_3018
    b5_3024)))))
    (join (join (join (join b5_3030
    b5_3036)
    (join b5_3042
    b5_3048))
    (join (join b5_3054
    b5_3060)
    (join b5_3066
    (join b5_3072
    b5_3078))))
    (join (join (join b5_3084
    b5_3090)
    (join b5_3096
    b5_3102))
    (join (join b5_3108
    b5_3114)
    (join b5_3120
    (join b5_3126
    b5_3132))))))
    (join (join (join (join (join b5_3138
    b5_3144)
    (join b5_3150
    b5_3156))
    (join (join b5_3162
    b5_3168)
    (join b5_3174
    b5_3180)))
    (join (join (join b5_3186
    b5_3192)
    (join b5_3198
    b5_3204))
    (join (join b5_3210
    b5_3216)
    (join b5_3222
    (join b5_3228
    b5_3234)))))
    (join (join (join (join b5_3240
    b5_3246)
    (join b5_3252
    b5_3258))
    (join (join b5_3264
    b5_3270)
    (join b5_3276
    (join b5_3282
    b5_3288))))
    (join (join (join b5_3294
    b5_3300)
    (join b5_3306
    b5_3312))
    (join (join b5_3318
    b5_3324)
    (join b5_3330
    (join b5_3336
    b5_3338)))))))))) (by decide +kernel)

private theorem level6 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 6 :=
  finish H (idx := 1136) f hd
    (join (join (join (join (join (join (join b6_5
    (join b6_10
    b6_15))
    (join (join b6_20
    b6_25)
    (join b6_30
    b6_35)))
    (join (join b6_40
    (join b6_45
    b6_50))
    (join (join b6_55
    b6_60)
    (join b6_65
    b6_70))))
    (join (join (join b6_75
    (join b6_80
    b6_85))
    (join (join b6_90
    b6_95)
    (join b6_100
    b6_105)))
    (join (join b6_110
    (join b6_115
    b6_120))
    (join (join b6_125
    b6_130)
    (join b6_135
    b6_140)))))
    (join (join (join (join b6_145
    (join b6_150
    b6_155))
    (join (join b6_160
    b6_165)
    (join b6_170
    b6_175)))
    (join (join b6_180
    (join b6_185
    b6_190))
    (join (join b6_195
    b6_200)
    (join b6_205
    b6_210))))
    (join (join (join b6_215
    (join b6_220
    b6_225))
    (join (join b6_230
    b6_235)
    (join b6_240
    b6_245)))
    (join (join (join b6_250
    b6_255)
    (join b6_260
    b6_265))
    (join (join b6_270
    b6_275)
    (join b6_280
    b6_285))))))
    (join (join (join (join (join b6_290
    (join b6_295
    b6_300))
    (join (join b6_305
    b6_310)
    (join b6_315
    b6_320)))
    (join (join b6_325
    (join b6_330
    b6_335))
    (join (join b6_340
    b6_345)
    (join b6_350
    b6_355))))
    (join (join (join b6_360
    (join b6_365
    b6_370))
    (join (join b6_375
    b6_380)
    (join b6_385
    b6_390)))
    (join (join b6_395
    (join b6_400
    b6_405))
    (join (join b6_410
    b6_415)
    (join b6_420
    b6_425)))))
    (join (join (join (join b6_430
    (join b6_435
    b6_440))
    (join (join b6_445
    b6_450)
    (join b6_455
    b6_460)))
    (join (join b6_465
    (join b6_470
    b6_475))
    (join (join b6_480
    b6_485)
    (join b6_490
    b6_495))))
    (join (join (join b6_500
    (join b6_505
    b6_510))
    (join (join b6_515
    b6_520)
    (join b6_525
    b6_530)))
    (join (join (join b6_535
    b6_540)
    (join b6_545
    b6_550))
    (join (join b6_555
    b6_560)
    (join b6_565
    b6_570)))))))
    (join (join (join (join (join (join b6_575
    (join b6_580
    b6_585))
    (join (join b6_590
    b6_595)
    (join b6_600
    b6_605)))
    (join (join b6_610
    (join b6_615
    b6_620))
    (join (join b6_625
    b6_630)
    (join b6_635
    b6_640))))
    (join (join (join b6_645
    (join b6_650
    b6_655))
    (join (join b6_660
    b6_665)
    (join b6_670
    b6_675)))
    (join (join b6_680
    (join b6_685
    b6_690))
    (join (join b6_695
    b6_700)
    (join b6_705
    b6_710)))))
    (join (join (join (join b6_715
    (join b6_720
    b6_725))
    (join (join b6_730
    b6_735)
    (join b6_740
    b6_745)))
    (join (join b6_750
    (join b6_755
    b6_760))
    (join (join b6_765
    b6_770)
    (join b6_775
    b6_780))))
    (join (join (join b6_785
    (join b6_790
    b6_795))
    (join (join b6_800
    b6_805)
    (join b6_810
    b6_815)))
    (join (join (join b6_820
    b6_825)
    (join b6_830
    b6_835))
    (join (join b6_840
    b6_845)
    (join b6_850
    b6_855))))))
    (join (join (join (join (join b6_860
    (join b6_865
    b6_870))
    (join (join b6_875
    b6_880)
    (join b6_885
    b6_890)))
    (join (join b6_895
    (join b6_900
    b6_905))
    (join (join b6_910
    b6_915)
    (join b6_920
    b6_925))))
    (join (join (join b6_930
    (join b6_935
    b6_940))
    (join (join b6_945
    b6_950)
    (join b6_955
    b6_960)))
    (join (join b6_965
    (join b6_970
    b6_975))
    (join (join b6_980
    b6_985)
    (join b6_990
    b6_995)))))
    (join (join (join (join b6_1000
    (join b6_1005
    b6_1010))
    (join (join b6_1015
    b6_1020)
    (join b6_1025
    b6_1030)))
    (join (join b6_1035
    (join b6_1040
    b6_1045))
    (join (join b6_1050
    b6_1055)
    (join b6_1060
    b6_1065))))
    (join (join (join b6_1070
    (join b6_1075
    b6_1080))
    (join (join b6_1085
    b6_1090)
    (join b6_1095
    b6_1100)))
    (join (join (join b6_1105
    b6_1110)
    (join b6_1115
    b6_1120))
    (join (join b6_1125
    b6_1130)
    (join b6_1135
    b6_1137)))))))) (by decide +kernel)

private theorem level7 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 7 :=
  finish H (idx := 176) f hd
    (join (join (join (join (join b7_4
    b7_8)
    (join b7_12
    (join b7_16
    b7_20)))
    (join (join b7_24
    (join b7_28
    b7_32))
    (join b7_36
    (join b7_40
    b7_44))))
    (join (join (join b7_48
    b7_52)
    (join b7_56
    (join b7_60
    b7_64)))
    (join (join b7_68
    (join b7_72
    b7_76))
    (join b7_80
    (join b7_84
    b7_88)))))
    (join (join (join (join b7_92
    b7_96)
    (join b7_100
    (join b7_104
    b7_108)))
    (join (join b7_112
    (join b7_116
    b7_120))
    (join b7_124
    (join b7_128
    b7_132))))
    (join (join (join b7_136
    (join b7_140
    b7_144))
    (join b7_148
    (join b7_152
    b7_156)))
    (join (join b7_160
    (join b7_164
    b7_168))
    (join b7_172
    (join b7_176
    b7_177)))))) (by decide +kernel)

private theorem level8 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 8 :=
  finish H (idx := 47) f hd
    (join (join (join b8_4
    (join b8_8
    b8_12))
    (join b8_16
    (join b8_20
    b8_24)))
    (join (join b8_28
    (join b8_32
    b8_36))
    (join b8_40
    (join b8_44
    b8_48)))) (by decide +kernel)

private theorem level9 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 9 :=
  finish H (idx := 7) f hd
    (join b9_3
    (join b9_6
    b9_8)) (by decide +kernel)

private theorem level10 (f : I ≃ V) (hd : 22 < H.edgeFinset.card) : Alternative H 10 :=
  finish H (idx := 1) f hd
    b10_2 (by decide +kernel)

-- END LEVELS

/-- Every strictly dense graph on ten vertices satisfies DBTL. -/
theorem dbtl_of_card_eq_ten (hn : Fintype.card V = 10)
    (hd : Nat.choose 10 2 < 2 * H.edgeFinset.card) : DBTLPrep.SatisfiesDBTL H := by
  by_cases hp : trianglePackingNumber H ≤ 1
  · rw [← CardSeven.dbtlEqIntegralPrep]
    exact IntegralPrep.dbtl_of_nu_le_one H (by rwa [hn])
      (fun _ h ↦ (card_le_trianglePackingNumber h).trans hp)
  change 45 < 2 * H.edgeFinset.card at hd
  have d : 22 < H.edgeFinset.card := by omega
  let f : I ≃ V := Fintype.equivOfCardEq (by rw [hn]; rfl)
  obtain ⟨P,hP,hc⟩ := exists_max_trianglePacking H
  rcases level3 H f d with ⟨A,hA⟩ | h3
  · exact ⟨A,P,hP,by omega⟩
  rcases level4 H f d with ⟨A,hA⟩ | h4
  · exact ⟨A,P,hP,by omega⟩
  rcases level5 H f d with ⟨A,hA⟩ | h5
  · exact ⟨A,P,hP,by omega⟩
  rcases level6 H f d with ⟨A,hA⟩ | h6
  · exact ⟨A,P,hP,by omega⟩
  rcases level7 H f d with ⟨A,hA⟩ | h7
  · exact ⟨A,P,hP,by omega⟩
  rcases level8 H f d with ⟨A,hA⟩ | h8
  · exact ⟨A,P,hP,by omega⟩
  rcases level9 H f d with ⟨A,hA⟩ | h9
  · exact ⟨A,P,hP,by omega⟩
  rcases level10 H f d with ⟨A,hA⟩ | h10
  · exact ⟨A,P,hP,by omega⟩
  have c := cutBound H f 0 31 20 (by intro i j _; simp) (by decide +kernel)
  exact ⟨_,P,hP,c.trans (by omega)⟩

/-- Every strictly dense graph on at most ten vertices satisfies DBTL. -/
theorem dbtl_of_card_le_ten (hn : Fintype.card V ≤ 10)
    (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card) : SatisfiesDBTL H := by
  rcases hn.eq_or_lt with h | h
  · exact dbtl_of_card_eq_ten H h (by rwa [h] at hd)
  exact CardNine.dbtl_of_card_le_nine H (by omega) hd

/-- Tuza’s inequality for a split partition with a clique finset of size at most ten. -/
theorem erdos_167_split_card_le_ten {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (K : Finset W) (hK : K.card ≤ 10)
    (hKc : G.IsClique (K : Set W)) (hIi : G.IsIndepSet (K : Set W)ᶜ) (k : ℕ)
    (hk : ∀ T, SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    SimpleGraph.CanBeMadeTriangleFree G (2 * k) := by
  classical
  exact DBTLPrep.split_graph_tuza_of_dbtl G K hKc hIi
    (fun F _ hd ↦ dbtl_of_card_le_ten F (by rwa [Fintype.card_coe])
      (by rwa [Fintype.card_coe])) k hk

/-- Set formulation of Tuza’s inequality for a split partition with at most ten clique vertices. -/
theorem erdos_167_split_card_le_ten_set {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (K : Set W) [Fintype K] (hK : Fintype.card K ≤ 10)
    (hKc : G.IsClique K) (hIi : G.IsIndepSet Kᶜ) (k : ℕ)
    (hk : ∀ T, SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    SimpleGraph.CanBeMadeTriangleFree G (2 * k) :=
  erdos_167_split_card_le_ten G K.toFinset (by rwa [Set.toFinset_card])
    (by rwa [Set.coe_toFinset]) (by rwa [Set.coe_toFinset]) k hk

private def exampleMask (extra : Bool) : ℕ :=
  if extra then 16545843837839 else 16545843821455

namespace Cert

def exampleGraph (extra : Bool) : SimpleGraph I :=
  fromRel fun i j ↦ (exampleMask extra).testBit (pos i j)

instance exampleDec (extra : Bool) : DecidableRel (exampleGraph extra).Adj := by
  unfold exampleGraph
  infer_instance

end Cert

/-- The ten-vertex boundary example just below the density threshold. -/
abbrev boundaryGraph := exampleGraph false
/-- A ten-vertex graph attaining equality just above the density threshold. -/
abbrev tightGraph := exampleGraph true

/-- The boundary graph has 22 edges. -/
theorem boundarySize : boundaryGraph.edgeFinset.card = 22 := by decide +kernel
/-- The equality graph has 23 edges. -/
theorem tightSize : tightGraph.edgeFinset.card = 23 := by decide +kernel

private def pairs (extra : Bool) : List (I × I) :=
  [(0,1),(0,2),(0,3),(0,6),(0,7),(1,2),(1,4),(1,5),(1,8),(2,4),(2,5),(2,8),
   (3,4),(3,5),(3,6),(3,7),(4,9),(5,9),(6,8),(6,9),(7,8),(7,9)] ++
    if extra then [(4,5)] else []

private def cost (extra : Bool) (f : I → Bool) :=
  (pairs extra).countP fun e ↦ f e.1 == f e.2

private def colours (a b c d e f g h i j : Bool) (x : I) :=
  [a,b,c,d,e,f,g,h,i,j][x.val]?.getD false

private theorem costs (extra : Bool) (f : I → Bool) :
    5 + extra.toNat ≤ cost extra f := by
  have check : ∀ x a b c d e g h i j l : Bool,
      5 + x.toNat ≤ cost x (colours a b c d e g h i j l) := by
    decide +kernel
  have decomp : colours (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) = f := by
    funext x
    fin_cases x <;> rfl
  exact decomp ▸ check extra (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)

private theorem lower (extra : Bool) (A : Finset I) :
    5 + extra.toNat ≤ ((exampleGraph extra).edgeFinset \ cutEdges (exampleGraph extra) A).card := by
  let f := fun i ↦ decide (i ∈ A)
  let g := fun e : I × I ↦ s(e.1,e.2)
  let p := fun e : I × I ↦ f e.1 == f e.2
  have nodup : ((pairs extra).map g).Nodup := by cases extra <;> decide +kernel
  have nd : (((pairs extra).filter p).map g).Nodup :=
    nodup.sublist ((List.filter_sublist ..).map g)
  refine (costs extra f).trans ?_
  unfold cost
  rw [List.countP_eq_length_filter, ← List.length_map (f := g), ← List.toFinset_card_of_nodup nd]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  rw [List.mem_filter] at he
  have adj : ∀ z : Bool, ∀ e ∈ pairs z, (exampleGraph z).Adj e.1 e.2 := by decide +kernel
  rw [mem_monoEdges_mk_iff]
  refine ⟨adj _ _ he.1, ?_⟩
  have same : (decide (u ∈ A) == decide (v ∈ A)) = true := he.2
  simp at same
  tauto

private def hits (extra : Bool) : Finset (Sym2 I) :=
  if extra then {s(0,3),s(1,2),s(4,5)} else {s(0,3),s(1,2)}

private theorem upperPacking (extra : Bool) :
    trianglePackingNumber (exampleGraph extra) ≤ 2 + extra.toNat := by
  obtain ⟨P,hP,c⟩ := exists_max_trianglePacking (exampleGraph extra)
  rw [← c]
  apply card_le_of_isTrianglePacking_and_transversal hP
  refine ⟨hits extra, ?_, by cases extra <;> decide, ?_⟩
  · have all : ∀ z : Bool, ∀ e ∈ hits z, e ∈ (exampleGraph z).edgeFinset := by decide +kernel
    exact fun e he ↦ SimpleGraph.mem_edgeFinset.mp (all extra e he)
  intro t ht
  obtain ⟨i,j,k,a,b,c,rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have free : ∀ z : Bool, ∀ i j k : I,
      ((exampleGraph z).deleteEdges (hits z)).Adj i j →
      ((exampleGraph z).deleteEdges (hits z)).Adj i k →
      ¬ ((exampleGraph z).deleteEdges (hits z)).Adj j k := by decide +kernel
  exact free extra i j k (ht.1 (by simp) (by simp) a)
    (ht.1 (by simp) (by simp) b) (ht.1 (by simp) (by simp) c)

private theorem packed (G : SimpleGraph I) {m n w : ℕ}
    (h : Have G (Equiv.refl I) m) (p : checkPack n m w) : n ≤ trianglePackingNumber G := by
  obtain ⟨_,ht,c,_⟩ := packWithLoss G (Equiv.refl I) ∅ (fun i j t ↦ Or.inl (h i j t)) p
  rw [Finset.card_empty, Nat.add_zero] at c
  exact c.trans (card_le_trianglePackingNumber ht)

private theorem examplePacking (extra : Bool) :
    trianglePackingNumber (exampleGraph extra) = 2 + extra.toNat := by
  refine le_antisymm (upperPacking extra) ?_
  apply packed _ (m := exampleMask extra) (w := 541630210)
  · change ∀ i j : I, (exampleMask extra).testBit (pos i j) → (exampleGraph extra).Adj i j
    cases extra <;> decide +kernel
  cases extra <;> decide +kernel

private theorem optimal (extra : Bool) :
    ∃ A, ((exampleGraph extra).edgeFinset \ cutEdges (exampleGraph extra) A).card =
      5 + extra.toNat := by
  have av : Avoid (exampleGraph extra) (Equiv.refl I) (upper ^^^ exampleMask extra) := by
    change ∀ i j : I, (exampleGraph extra).Adj i j →
      (upper ^^^ exampleMask extra).testBit (pos i j) = false
    cases extra <;> decide +kernel
  have u := cutBound _ _ _ 206 (5 + extra.toNat) av (by cases extra <;> decide +kernel)
  exact ⟨_, le_antisymm u (lower _ _)⟩

/-- The boundary graph has packing number two. -/
theorem boundaryPacking : trianglePackingNumber boundaryGraph = 2 := examplePacking false

/-- Five deletions are necessary and sufficient to make the boundary graph bipartite. -/
theorem boundaryCut : IsLeast {m : ℕ | ∃ A,
    (boundaryGraph.edgeFinset \ cutEdges boundaryGraph A).card = m} 5 :=
  ⟨optimal false, by rintro _ ⟨A,rfl⟩; exact lower false A⟩

/-- The boundary graph violates DBTL. -/
theorem boundaryCounterexample : ¬ DBTLPrep.SatisfiesDBTL boundaryGraph := by
  rintro ⟨A,P,h,c⟩
  have u := card_le_trianglePackingNumber h
  rw [boundaryPacking] at u
  have l : 5 ≤ (boundaryGraph.edgeFinset \ cutEdges boundaryGraph A).card := lower false A
  omega

/-- The equality graph has packing number three. -/
theorem tightPacking : trianglePackingNumber tightGraph = 3 := examplePacking true

/-- Every cut leaves at least six edges of the equality graph inside its parts. -/
theorem tightEveryCut (A : Finset I) :
    6 ≤ (tightGraph.edgeFinset \ cutEdges tightGraph A).card := lower true A

/-- A cut attains twice the triangle packing number in the equality graph. -/
theorem tightOptimal : ∃ A, (tightGraph.edgeFinset \ cutEdges tightGraph A).card =
    2 * trianglePackingNumber tightGraph := by
  rw [tightPacking]
  exact optimal true

/-- The complete graph on ten vertices has packing number thirteen. -/
theorem completePacking : trianglePackingNumber (⊤ : SimpleGraph (Fin 10)) = 13 := by
  refine le_antisymm ?_ (packed _ (m := upper) (w := 210430650870531741861832763962542984975)
    ?_ (by decide +kernel))
  · obtain ⟨P,hP,c⟩ := exists_max_trianglePacking (⊤ : SimpleGraph I)
    have four (x : I) : (P.filter fun t ↦ x ∈ t).card ≤ 4 := by
      let S := P.filter fun t ↦ x ∈ t
      have dis : (S : Set (Finset I)).PairwiseDisjoint (fun t ↦ t.erase x) := by
        intro u hu v hv ne
        obtain ⟨a,b⟩ := Finset.mem_filter.mp hu
        obtain ⟨d,e⟩ := Finset.mem_filter.mp hv
        rw [Function.onFun, Finset.disjoint_left]
        intro y hy hz
        obtain ⟨l,m⟩ := Finset.mem_erase.mp hy
        exact l (Finset.card_le_one.mp (hP.2 a d ne) _
          (Finset.mem_inter.mpr ⟨m,(Finset.mem_erase.mp hz).2⟩) _ (Finset.mem_inter.mpr ⟨b,e⟩))
      have sub : S.biUnion (fun t ↦ t.erase x) ⊆ Finset.univ.erase x := by
        intro y hy
        obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,Finset.mem_univ _⟩
      have l := Finset.card_le_card sub
      rw [Finset.card_biUnion dis, Finset.sum_congr rfl
        (show ∀ t ∈ S, (t.erase x).card = 2 from fun t ht ↦ by
          obtain ⟨a,b⟩ := Finset.mem_filter.mp ht
          rw [Finset.card_erase_of_mem b, (hP.1 _ a).card_eq]),
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x)] at l
      change S.card * 2 ≤ 9 at l
      change S.card ≤ 4
      omega
    have aux (x : I) : (∑ t ∈ P, if x ∈ t then (1 : ℕ) else 0) ≤ 4 := by
      simpa using four x
    have l := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ aux x)
    rw [Finset.sum_comm] at l
    have three (t : Finset I) (ht : t ∈ P) :
        (∑ x : I, if x ∈ t then (1 : ℕ) else 0) = 3 := by
      simpa using (hP.1 t ht).card_eq
    rw [Finset.sum_congr rfl three, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, c] at l
    change trianglePackingNumber (⊤ : SimpleGraph I) * 3 ≤ 40 at l
    omega
  · change ∀ i j : I, upper.testBit (pos i j) → i ≠ j
    decide +kernel

private def colour (i : I) := if i.val < 3 then i.val else if i.val < 6 then 3 else 4

/-- A sparse ten-vertex witness to failure of DBTL without density. -/
def sparseGraph : SimpleGraph (Fin 10) :=
  fromRel fun x y ↦ (colour x + 1) % 5 = colour y

/-- Adjacency in the sparse witness is decidable. -/
instance sparseDec : DecidableRel sparseGraph.Adj := by unfold sparseGraph; infer_instance

/-- The sparse witness has 21 edges. -/
theorem sparseSize : sparseGraph.edgeFinset.card = 21 := by decide +kernel

/-- The sparse witness violates DBTL. -/
theorem sparseCounterexample : ¬ DBTLPrep.SatisfiesDBTL sparseGraph := by
  rintro ⟨A,P,h,c⟩
  have empty : P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have cl := h.1 t ht
    obtain ⟨x,y,z,a,b,d,rfl⟩ := Finset.card_eq_three.mp cl.card_eq
    have free : ∀ i j k : I, sparseGraph.Adj i j → sparseGraph.Adj i k →
        ¬ sparseGraph.Adj j k := by decide +kernel
    exact free x y z (cl.1 (by simp) (by simp) a) (cl.1 (by simp) (by simp) b)
      (cl.1 (by simp) (by simp) d)
  rw [empty, Finset.card_empty, Nat.mul_zero, Nat.le_zero, Finset.card_eq_zero] at c
  have diff (x y : I) (e : sparseGraph.Adj x y) : x ∈ A ↔ y ∉ A := by
    have n : s(x,y) ∉ sparseGraph.edgeFinset \ cutEdges sparseGraph A := by simp [c]
    rw [mem_monoEdges_mk_iff] at n
    tauto
  have a := diff 0 1 (by decide)
  have b := diff 1 2 (by decide)
  have d := diff 2 3 (by decide)
  have e := diff 3 6 (by decide)
  have f := diff 6 0 (by decide)
  tauto

/-- The equality witness satisfies DBTL. -/
theorem tightDBTL : DBTLPrep.SatisfiesDBTL tightGraph :=
  dbtl_of_card_eq_ten tightGraph rfl (by rw [tightSize]; decide)

end Erdos167.CardTen
