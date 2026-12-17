import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep
import Erdos167Split.IntegralPrep
import Erdos167Split.CardSeven
import Erdos167Split.CardEight
import Erdos167Split.CardNine.Cert0
import Erdos167Split.CardNine.Cert1
import Erdos167Split.CardNine.Cert2
import Erdos167Split.CardNine.Cert3

/-!
# Split partitions with clique part at most nine

The four main theorems establish DBTL and split-graph Tuza through order nine.
The remaining declarations describe complete, equality and sparse examples.

At each threshold k the certificate forces either a cut of cost at most 2k−2
or a packing of k triangles. A failed edge test supplies a new absence.
An earlier state may use any subset of the absences under a permutation.
The density test uses the same accounting as a cut with empty first side.
-/

open SimpleGraph hiding edge
namespace Erdos167.CardNine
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

private theorem flipPos (i j : I) : pos i j = pos j i := by
  rw [pos, pos, min_comm, max_comm]

private theorem decodePos (i j : I) (h : i < j) :
    digit (pos i j / 9) = i ∧ digit (pos i j) = j := by
  simp only [digit, pos, min_eq_left (show i.val ≤ j.val from h.le), max_eq_right (show i.val ≤ j.val from h.le), Fin.ext_iff]
  omega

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

private theorem rowBit {i j : I} {a n : ℕ} (l : i.val < n)
    (h : a.testBit i.val = a.testBit j.val) :
    (rows a n).testBit (9*i.val+j.val) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows, Nat.testBit_or, Bool.or_eq_true]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|e
    · right
      have b : (511 : ℕ).testBit j.val = true := by
        rw [show 511 = 2^9-1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true j.isLt
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, decide_eq_true (by omega),
        Bool.true_and, h]
      cases hj : a.testBit j.val <;> simp [Nat.testBit_xor, b, hj]
    exact Or.inl (ih e)

private theorem cutBound (f : I ≃ V) (m a n : ℕ) (hm : Avoid H f m)
    (hc : small n (mono a &&& (2417851639229258349412351 ^^^ m))) :
    (H.edgeFinset \ cutEdges H ((Finset.univ.filter fun i : I ↦ a.testBit i.val).image f)).card ≤ n := by
  obtain ⟨R,c,r⟩ := cover hc
  let A := Finset.univ.filter fun i : I ↦ a.testBit i.val
  let g := fun x : ℕ ↦ s(f (digit (x/9)), f (digit x))
  refine le_trans ?_ ((Finset.card_image_le (s := R) (f := g)).trans c)
  have aux (i j : I) (l : i < j) (adj : H.Adj (f i) (f j)) (he : i ∈ A ↔ j ∈ A) :
      s(f i, f j) ∈ R.image g := by
    refine Finset.mem_image.mpr ⟨pos i j,r _ ?_,by
      simp only [g, (decodePos i j l).1, (decodePos i j l).2]⟩
    have u : ∀ i j : I, i < j → upper.testBit (pos i j) = true := by decide +kernel
    have b : (2417851639229258349412351 : ℕ).testBit (pos i j) = true := by
      rw [show 2417851639229258349412351 = 2^81-1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by unfold pos; omega)
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have e : pos i j = 9*i.val+j.val := by
      simp [pos, min_eq_left (show i.val ≤ j.val from l.le), max_eq_right (show i.val ≤ j.val from l.le)]
    rw [Nat.testBit_and, mono, Nat.testBit_and, u i j l, Nat.testBit_xor, b, hm i j adj, e,
      rowBit i.isLt (Bool.eq_iff_iff.mpr he)]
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

omit [DecidableRel H.Adj] [Fintype V] in
private theorem packSound (f : I ≃ V) {n m w : ℕ} (hm : Have H f m)
    (hc : checkPack n m w) :
    ∃ T, H.IsTrianglePacking T ∧ n ≤ T.card ∧
      ∀ t ∈ T, ∀ x y : I, f x ∈ t → f y ∈ t → x ≠ y → m.testBit (pos x y) := by
  induction n generalizing m w with
  | zero => exact ⟨∅, isTrianglePacking_empty H, by simp⟩
  | succ n ih =>
    let i := digit w
    let j := digit (w/9)
    let k := digit (w/81)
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
    obtain ⟨T,ht,c,r⟩ := ih (m := m ^^^ b)
      (fun x y h ↦ hm x y (remBit _ h).1) hc.2
    have cl : H.IsNClique 3 s := by
      apply isNClique_three_triple <;> apply hm <;> apply subBit <;>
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

private theorem posEq {i j x y : I} (h : pos i j = pos x y) :
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  unfold pos at h
  have a : min i.val j.val = min x.val y.val := by
    have : max i.val j.val < 9 := max_lt i.isLt j.isLt
    have : max x.val y.val < 9 := max_lt x.isLt y.isLt
    omega
  have b : max i.val j.val = max x.val y.val := by omega
  simp only [min_def, max_def] at a b
  grind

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
  ∀ f : I ≃ V, Avoid H f (mask id 17 (state table idx)) → Alternative H k


private theorem jumpSound {k : ℕ} {table : Table} {idx m z : ℕ}
    (hd : 18 < H.edgeFinset.card)
    (prev : ∀ j < idx, Valid H k table j) (f : I ≃ V) (hm : Avoid H f m)
    (h : jump k table idx m z) : Alternative H k := by
  unfold jump at h
  split at h
  · exact Or.inl ⟨_, cutBound H f m z _ hm h⟩
  split at h
  · have c := cutBound H f m 0 18 hm h
    have e : cutEdges H ∅ = ∅ := by
      ext x
      cases x using Sym2.ind
      simp [mem_cutEdges_mk_iff]
    simp only [Nat.zero_testBit, Bool.false_eq_true, Finset.filter_false,
      Finset.image_empty, e, Finset.sdiff_empty] at c
    omega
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
    (hd : 18 < H.edgeFinset.card)
    (prev : ∀ j < idx, Valid H k table j) (f : I ≃ V) (hm : Avoid H f m)
    (hp : Have H f known) (h : checkEdges k table idx m w n r known) : Alternative H k := by
  induction n generalizing r known with
  | zero =>
    obtain ⟨_,ht,c,_⟩ := packSound H f hp (show checkPack k known w from h)
    exact Or.inr (c.trans (card_le_trianglePackingNumber ht))
  | succ n ih =>
    rw [checkEdges, Bool.and_eq_true] at h
    let x := digit r
    let y := digit (r/9)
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
    (hd : 18 < H.edgeFinset.card) (b : Block k table 0 (idx+1))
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
  rw [show mask id 17 0 = 0 by decide +kernel, Nat.zero_testBit]

-- BEGIN LEVELS
private theorem level3 (f : I ≃ V) (hd : 18 < H.edgeFinset.card) : Alternative H 3 :=
  finish H (idx := 2066) f hd
    (join (join (join (join (join (join (join b3_12
    b3_24)
    (join b3_36
    (join b3_48
    b3_60)))
    (join (join b3_72
    b3_84)
    (join b3_96
    (join b3_108
    b3_120))))
    (join (join (join b3_132
    b3_144)
    (join b3_156
    (join b3_168
    b3_180)))
    (join (join b3_192
    (join b3_204
    b3_216))
    (join b3_228
    (join b3_240
    b3_252)))))
    (join (join (join (join b3_264
    b3_276)
    (join b3_288
    (join b3_300
    b3_312)))
    (join (join b3_324
    (join b3_336
    b3_348))
    (join b3_360
    (join b3_372
    b3_384))))
    (join (join (join b3_396
    b3_408)
    (join b3_420
    (join b3_432
    b3_444)))
    (join (join b3_456
    (join b3_468
    b3_480))
    (join b3_492
    (join b3_504
    b3_516))))))
    (join (join (join (join (join b3_528
    b3_540)
    (join b3_552
    (join b3_564
    b3_576)))
    (join (join b3_588
    b3_600)
    (join b3_612
    (join b3_624
    b3_636))))
    (join (join (join b3_648
    b3_660)
    (join b3_672
    (join b3_684
    b3_696)))
    (join (join b3_708
    (join b3_720
    b3_732))
    (join b3_744
    (join b3_756
    b3_768)))))
    (join (join (join (join b3_780
    b3_792)
    (join b3_804
    (join b3_816
    b3_828)))
    (join (join b3_840
    (join b3_852
    b3_864))
    (join b3_876
    (join b3_888
    b3_900))))
    (join (join (join b3_912
    b3_924)
    (join b3_936
    (join b3_948
    b3_960)))
    (join (join b3_972
    (join b3_984
    b3_996))
    (join b3_1008
    (join b3_1020
    b3_1032)))))))
    (join (join (join (join (join (join b3_1044
    b3_1056)
    (join b3_1068
    (join b3_1080
    b3_1092)))
    (join (join b3_1104
    b3_1116)
    (join b3_1128
    (join b3_1140
    b3_1152))))
    (join (join (join b3_1164
    b3_1176)
    (join b3_1188
    (join b3_1200
    b3_1212)))
    (join (join b3_1224
    (join b3_1236
    b3_1248))
    (join b3_1260
    (join b3_1272
    b3_1284)))))
    (join (join (join (join b3_1296
    b3_1308)
    (join b3_1320
    (join b3_1332
    b3_1344)))
    (join (join b3_1356
    (join b3_1368
    b3_1380))
    (join b3_1392
    (join b3_1404
    b3_1416))))
    (join (join (join b3_1428
    b3_1440)
    (join b3_1452
    (join b3_1464
    b3_1476)))
    (join (join b3_1488
    (join b3_1500
    b3_1512))
    (join b3_1524
    (join b3_1536
    b3_1548))))))
    (join (join (join (join (join b3_1560
    b3_1572)
    (join b3_1584
    (join b3_1596
    b3_1608)))
    (join (join b3_1620
    (join b3_1632
    b3_1644))
    (join b3_1656
    (join b3_1668
    b3_1680))))
    (join (join (join b3_1692
    b3_1704)
    (join b3_1716
    (join b3_1728
    b3_1740)))
    (join (join b3_1752
    (join b3_1764
    b3_1776))
    (join b3_1788
    (join b3_1800
    b3_1812)))))
    (join (join (join (join b3_1824
    b3_1836)
    (join b3_1848
    (join b3_1860
    b3_1872)))
    (join (join b3_1884
    (join b3_1896
    b3_1908))
    (join b3_1920
    (join b3_1932
    b3_1944))))
    (join (join (join b3_1956
    b3_1968)
    (join b3_1980
    (join b3_1992
    b3_2004)))
    (join (join b3_2016
    (join b3_2028
    b3_2040))
    (join b3_2052
    (join b3_2064
    b3_2067)))))))) (by decide +kernel)

private theorem level4 (f : I ≃ V) (hd : 18 < H.edgeFinset.card) : Alternative H 4 :=
  finish H (idx := 525) f hd
    (join (join (join (join (join b4_12
    b4_24)
    (join b4_36
    (join b4_48
    b4_60)))
    (join (join b4_72
    (join b4_84
    b4_96))
    (join b4_108
    (join b4_120
    b4_132))))
    (join (join (join b4_144
    b4_156)
    (join b4_168
    (join b4_180
    b4_192)))
    (join (join b4_204
    (join b4_216
    b4_228))
    (join b4_240
    (join b4_252
    b4_264)))))
    (join (join (join (join b4_276
    b4_288)
    (join b4_300
    (join b4_312
    b4_324)))
    (join (join b4_336
    (join b4_348
    b4_360))
    (join b4_372
    (join b4_384
    b4_396))))
    (join (join (join b4_408
    b4_420)
    (join b4_432
    (join b4_444
    b4_456)))
    (join (join b4_468
    (join b4_480
    b4_492))
    (join b4_504
    (join b4_516
    b4_526)))))) (by decide +kernel)

private theorem level5 (f : I ≃ V) (hd : 18 < H.edgeFinset.card) : Alternative H 5 :=
  finish H (idx := 186) f hd
    (join (join (join (join b5_8
    (join b5_16
    b5_24))
    (join b5_32
    (join b5_40
    b5_48)))
    (join (join b5_56
    (join b5_64
    b5_72))
    (join b5_80
    (join b5_88
    b5_96))))
    (join (join (join b5_104
    (join b5_112
    b5_120))
    (join b5_128
    (join b5_136
    b5_144)))
    (join (join b5_152
    (join b5_160
    b5_168))
    (join b5_176
    (join b5_184
    b5_187))))) (by decide +kernel)

private theorem level6 (f : I ≃ V) (hd : 18 < H.edgeFinset.card) : Alternative H 6 :=
  finish H (idx := 27) f hd
    (join (join b6_8
    b6_16)
    (join b6_24
    b6_28)) (by decide +kernel)

private theorem level7 (f : I ≃ V) (hd : 18 < H.edgeFinset.card) : Alternative H 7 :=
  finish H (idx := 5) f hd
    b7_6 (by decide +kernel)

private theorem level8 (f : I ≃ V) (hd : 18 < H.edgeFinset.card) : Alternative H 8 :=
  finish H (idx := 1) f hd
    b8_2 (by decide +kernel)

-- END LEVELS

/-- Every graph on nine vertices with at least 19 edges satisfies DBTL. -/
theorem dbtl_of_card_eq_nine (hn : Fintype.card V = 9)
    (hd : Nat.choose 9 2 < 2 * H.edgeFinset.card) : DBTLPrep.SatisfiesDBTL H := by
  by_cases hp : trianglePackingNumber H ≤ 1
  · rw [← CardSeven.dbtlEqIntegralPrep]
    exact IntegralPrep.dbtl_of_nu_le_one H (by rwa [hn])
      (fun _ h ↦ (card_le_trianglePackingNumber h).trans hp)
  change 36 < 2 * H.edgeFinset.card at hd
  have d : 18 < H.edgeFinset.card := by omega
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
  have c := cutBound H f 0 15 16 (by intro i j _; simp) (by decide +kernel)
  exact ⟨_,P,hP,c.trans (by omega)⟩

/-- Every graph on at most nine vertices with more than half of all pairs present satisfies DBTL. -/
theorem dbtl_of_card_le_nine (hn : Fintype.card V ≤ 9)
    (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card) : SatisfiesDBTL H := by
  rcases hn.eq_or_lt with h | h
  · exact dbtl_of_card_eq_nine H h (by rwa [h] at hd)
  exact CardEight.dbtl_of_card_le_eight H (by omega) hd

/-- Tuza’s inequality for a split partition with a clique part of at most nine vertices. -/
theorem erdos_167_split_card_le_nine {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (K : Finset W) (hK : K.card ≤ 9)
    (hKc : G.IsClique (K : Set W)) (hIi : G.IsIndepSet (K : Set W)ᶜ) (k : ℕ)
    (hk : ∀ T, SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    SimpleGraph.CanBeMadeTriangleFree G (2 * k) := by
  classical
  exact DBTLPrep.split_graph_tuza_of_dbtl G K hKc hIi
    (fun F _ hd ↦ dbtl_of_card_le_nine F (by rwa [Fintype.card_coe])
      (by rwa [Fintype.card_coe])) k hk

/-- Tuza’s inequality for a split partition whose clique part is given as a set of cardinality at
most nine. -/
theorem erdos_167_split_card_le_nine_set {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (K : Set W) [Fintype K] (hK : Fintype.card K ≤ 9)
    (hKc : G.IsClique K) (hIi : G.IsIndepSet Kᶜ) (k : ℕ)
    (hk : ∀ T, SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    SimpleGraph.CanBeMadeTriangleFree G (2 * k) :=
  erdos_167_split_card_le_nine G K.toFinset (by rwa [Set.toFinset_card])
    (by rwa [Set.coe_toFinset]) (by rwa [Set.coe_toFinset]) k hk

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

private theorem separate {X Y : Finset I} (h : (X ∩ Y).card ≤ 1) :
    Disjoint (cliquePairs X) (cliquePairs Y) := by
  rw [Finset.disjoint_left]
  intro e a b
  cases e using Sym2.ind
  rw [mem_cliquePairs_mk_iff] at a b
  exact a.2.2 (Finset.card_le_one.mp h _ (Finset.mem_inter.mpr ⟨a.1,b.1⟩)
    _ (Finset.mem_inter.mpr ⟨a.2.1,b.2.1⟩))

-- Rows, columns, and the two diagonal directions of the affine plane over three elements.
/-- The maximum number of edge-disjoint triangles in the complete graph on nine vertices is twelve.
-/
theorem completePacking : trianglePackingNumber (⊤ : SimpleGraph (Fin 9)) = 12 := by
  have avail : Have (⊤ : SimpleGraph I) (Equiv.refl I) upper := by
    change ∀ i j : I, upper.testBit (pos i j) → i ≠ j
    decide +kernel
  obtain ⟨_,h,c,_⟩ := packSound _ _ avail
    (show checkPack 12 upper 0x31fcdbb1c74da8ffaf0ab692437f0 by decide +kernel)
  refine le_antisymm ?_ (c.trans (card_le_trianglePackingNumber h))
  obtain ⟨P,hP,hc⟩ := exists_max_trianglePacking (⊤ : SimpleGraph I)
  have dis : (P : Set (Finset I)).PairwiseDisjoint cliquePairs :=
    fun _ ha _ hb ne ↦ separate (hP.2 ha hb ne)
  have sub : P.biUnion cliquePairs ⊆ cliquePairs (Finset.univ : Finset I) := by
    intro e he
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp he
    cases e using Sym2.ind
    rw [mem_cliquePairs_mk_iff] at ht ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, ht.2.2⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_biUnion dis, card_cliquePairs,
    Finset.sum_congr rfl (show ∀ t ∈ P, (cliquePairs t).card = 3 from fun t ht ↦ by
      rw [card_cliquePairs, (hP.1 t ht).card_eq]; rfl),
    Finset.sum_const, smul_eq_mul, hc] at bound
  change trianglePackingNumber (⊤ : SimpleGraph I) * 3 ≤ 36 at bound
  omega

private def inside (X A : Finset I) :=
  cliquePairs (X ∩ A) ∪ cliquePairs (X \ A)

private theorem insideSize (X A : Finset I) :
    (inside X A).card = (X ∩ A).card.choose 2 + (X \ A).card.choose 2 := by
  have d : Disjoint (X ∩ A) (X \ A) := by
    simp [Finset.disjoint_left]; tauto
  rw [inside, Finset.card_union_of_disjoint (separate (by rw [Finset.disjoint_iff_inter_eq_empty.mp d]; simp)),
    card_cliquePairs, card_cliquePairs]

private theorem insideSub (X A : Finset I) :
    inside X A ⊆ cliquePairs X := by
  intro e h
  cases e using Sym2.ind
  simp only [inside, Finset.mem_union, mem_cliquePairs_mk_iff, Finset.mem_inter,
    Finset.mem_sdiff] at h ⊢
  tauto

private theorem monoSub (G : SimpleGraph I) [DecidableRel G.Adj] (X A : Finset I)
    (cl : G.IsClique (X : Set I)) : inside X A ⊆ G.edgeFinset \ cutEdges G A := by
  intro e h
  cases e using Sym2.ind
  rw [mem_monoEdges_mk_iff]
  obtain ⟨a,b,c⟩ := (mem_cliquePairs_mk_iff _).mp (insideSub X A h)
  refine ⟨cl a b c, ?_⟩
  simp only [inside, Finset.mem_union, mem_cliquePairs_mk_iff, Finset.mem_inter,
    Finset.mem_sdiff] at h
  tauto

/-- Sixteen is the minimum number of monochromatic edges over all cuts of the complete graph on nine
vertices. -/
theorem completeCut :
    IsLeast {m : ℕ | ∃ A, ((⊤ : SimpleGraph (Fin 9)).edgeFinset \
      cutEdges (⊤ : SimpleGraph (Fin 9)) A).card = m} 16 := by
  have all (A : Finset I) :
      16 ≤ ((⊤ : SimpleGraph I).edgeFinset \ cutEdges (⊤ : SimpleGraph I) A).card := by
    refine le_trans ?_ (Finset.card_le_card (monoSub ⊤ Finset.univ A (fun _ _ _ _ ne ↦ ne)))
    rw [insideSize]
    have h := Finset.card_sdiff_add_card_inter Finset.univ A
    change _ + _ = 9 at h
    generalize (Finset.univ ∩ A).card = a at *
    generalize (Finset.univ \ A).card = b at *
    have l : a ≤ 9 := by omega
    rw [show b = 9-a by omega]
    interval_cases a <;> decide
  have c := cutBound (⊤ : SimpleGraph I) (Equiv.refl I) 0 15 16
    (by intro i j _; simp) (by decide +kernel)
  refine ⟨⟨_, le_antisymm c (all _)⟩, ?_⟩
  rintro _ ⟨A,rfl⟩
  exact all A

/-- An equality witness formed by two copies of the five-vertex clique sharing one vertex. -/
def tightGraph : SimpleGraph (Fin 9) :=
  fromRel fun x y ↦ (x.val ≤ 4 ∧ y.val ≤ 4) ∨ (4 ≤ x.val ∧ 4 ≤ y.val)

/-- Adjacency in the equality witness is decidable. -/
instance tightDec : DecidableRel tightGraph.Adj := by unfold tightGraph; infer_instance

/-- The equality witness has twenty edges. -/
theorem tightSize : tightGraph.edgeFinset.card = 20 := by decide +kernel

/-- The equality witness satisfies DBTL. -/
theorem tightDBTL : DBTLPrep.SatisfiesDBTL tightGraph :=
  dbtl_of_card_eq_nine tightGraph rfl (by rw [tightSize]; decide)

private def side (b : Bool) : Finset I :=
  if b then {0,1,2,3,4} else {4,5,6,7,8}

private theorem sideOf {s : Finset I} (h : tightGraph.IsNClique 3 s) :
    ∃ b, s ⊆ side b := by
  obtain ⟨i,j,k,a,b,c,rfl⟩ := Finset.card_eq_three.mp h.card_eq
  have all : ∀ x y z : I, tightGraph.Adj x y → tightGraph.Adj x z → tightGraph.Adj y z →
      ∃ d : Bool, x ∈ side d ∧ y ∈ side d ∧ z ∈ side d := by decide +kernel
  obtain ⟨d,x,y,z⟩ := all i j k (h.1 (by simp) (by simp) a)
    (h.1 (by simp) (by simp) b) (h.1 (by simp) (by simp) c)
  exact ⟨d, by simp [Finset.insert_subset_iff, x, y, z]⟩

private theorem tightUpper : trianglePackingNumber tightGraph ≤ 4 := by
  obtain ⟨P,h,c⟩ := exists_max_trianglePacking tightGraph
  have two (b : Bool) : (P.filter fun t ↦ t ⊆ side b).card ≤ 2 := by
    by_contra! contra
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp contra
    rw [Finset.mem_filter] at hx hy hz
    have size : (side b).card = 5 := by cases b <;> decide
    have cover : x ∪ y = side b := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hx.2 hy.2)
      have s := Finset.card_union_add_card_inter x y
      rw [(h.1 x hx.1).card_eq, (h.1 y hy.1).card_eq] at s
      have l := h.2 hx.1 hy.1 xy
      omega
    have sub : z ⊆ (x ∩ z) ∪ (y ∩ z) := by
      rw [← Finset.union_inter_distrib_right, cover]
      exact Finset.subset_inter hz.2 (Finset.Subset.refl _)
    have l := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [(h.1 z hz.1).card_eq] at l
    have a := h.2 hx.1 hz.1 xz
    have d := h.2 hy.1 hz.1 yz
    omega
  have sub : P ⊆ (P.filter fun t ↦ t ⊆ side true) ∪ (P.filter fun t ↦ t ⊆ side false) := by
    intro t ht
    obtain ⟨b,hb⟩ := sideOf (h.1 t ht)
    cases b <;> simp [ht,hb]
  rw [← c]
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (two true) (two false))

/-- Every cut of the equality witness leaves at least eight monochromatic edges. -/
theorem tightEveryCut (A : Finset (Fin 9)) :
    8 ≤ (tightGraph.edgeFinset \ cutEdges tightGraph A).card := by
  have four (b : Bool) : 4 ≤ (inside (side b) A).card := by
    rw [insideSize]
    have h := Finset.card_sdiff_add_card_inter (side b) A
    rw [show (side b).card = 5 by cases b <;> decide] at h
    generalize (side b ∩ A).card = x at *
    generalize (side b \ A).card = y at *
    have l : x ≤ 5 := by omega
    rw [show y = 5-x by omega]
    interval_cases x <;> decide
  have d := separate (X := side true) (Y := side false) (by decide +kernel)
  have cl (b : Bool) : tightGraph.IsClique (side b : Set I) := by
    have h : ∀ b : Bool, ∀ i j : I, i ∈ side b → j ∈ side b → i ≠ j → tightGraph.Adj i j :=
      by decide +kernel
    exact fun i hi j hj ↦ h b i j hi hj
  have l := Finset.card_le_card (Finset.union_subset
    (monoSub tightGraph _ A (cl true)) (monoSub tightGraph _ A (cl false)))
  rw [Finset.card_union_of_disjoint (d.mono (insideSub _ A) (insideSub _ A))] at l
  exact (Nat.add_le_add (four true) (four false)).trans l

/-- The equality witness packs exactly four edge-disjoint triangles at maximum. -/
theorem tightPacking : trianglePackingNumber tightGraph = 4 := by
  obtain ⟨A,P,h,c⟩ := tightDBTL
  have l := tightEveryCut A
  have u := tightUpper
  have b := card_le_trianglePackingNumber (G := tightGraph) (T := P) h
  omega

/-- Some cut of the equality witness leaves exactly twice the maximum triangle packing number in
monochromatic edges. -/
theorem tightOptimal : ∃ A, (tightGraph.edgeFinset \ cutEdges tightGraph A).card =
    2 * trianglePackingNumber tightGraph := by
  obtain ⟨A,P,h,c⟩ := tightDBTL
  refine ⟨A, le_antisymm (c.trans (Nat.mul_le_mul_left _ (card_le_trianglePackingNumber h))) ?_⟩
  rw [tightPacking]
  exact tightEveryCut A

-- The five colour classes have sizes 1, 1, 1, 3, 3 in cyclic order.
private def colour (i : I) := if i.val < 3 then i.val else if i.val < 6 then 3 else 4

/-- A blow-up of the five-cycle with cyclic part sizes 1, 1, 1, 3 and 3. -/
def sparseGraph : SimpleGraph (Fin 9) :=
  fromRel fun x y ↦ (colour x + 1) % 5 = colour y

/-- Adjacency in the five-cycle blow-up is decidable. -/
instance sparseDec : DecidableRel sparseGraph.Adj := by unfold sparseGraph; infer_instance

/-- The blow-up has seventeen edges, below the density threshold. -/
theorem sparseSize : sparseGraph.edgeFinset.card = 17 := by decide +kernel

/-- The seventeen-edge blow-up fails the DBTL inequality, illustrating the role of density. -/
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

end Erdos167.CardNine
