import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep
import Erdos167Split.IntegralPrep
import Erdos167Split.CardSeven

/-!
# Split partitions with clique part at most eight

Ali Uyar first reported a Lean proof for clique part at most eight on 3 December 2026
(https://zenodo.org/records/24765086, DOI 10.5281/zenodo.24765086).
This independent formalisation proves the result by a different route through DBTL.

At each threshold k, either some cut leaves at most 2k−2 edges or k triangles
pack. States record only missing pairs. Test the edges of a proposed packing.
A failure supplies another missing pair, enough for a cut or a previously
proved state after relabelling. Positive tests accumulate in a separate mask.
The Lean kernel checks each local test in the embedded certificate.

The cut membership and three-clique lemmas follow CardSeven.
-/

open SimpleGraph
namespace Erdos167.CardEight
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

private abbrev I := Fin 8
private def digit (x : ℕ) : I := ⟨x % 8, Nat.mod_lt _ (by decide)⟩
private def pos (i j : I) := 8 * (min i.val j.val) + max i.val j.val
private def edge (i j : I) : ℕ := 2 ^ pos i j

private theorem flipPos (i j : I) : pos i j = pos j i := by
  rw [pos, pos, min_comm, max_comm]

private theorem decodePos (i j : I) (h : i < j) :
    digit (pos i j / 8) = i ∧ digit (pos i j) = j := by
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

private def small : ℕ → ℕ → Bool
  | 0, m => m == 0
  | n+1, m => small n (m &&& (m-1))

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

private def rows (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rows a n ||| ((if a.testBit n then a else 255 ^^^ a) <<< (8*n))

private def upper : ℕ := 36240869367020798
private def mono (a : ℕ) := rows a 8 &&& upper

private theorem rowBit {i j : I} {a n : ℕ} (l : i.val < n)
    (h : a.testBit i.val = a.testBit j.val) :
    (rows a n).testBit (8*i.val+j.val) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows, Nat.testBit_or, Bool.or_eq_true]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|e
    · right
      have b : (255 : ℕ).testBit j.val = true := by
        rw [show 255 = 2^8-1 by decide, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true j.isLt
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, decide_eq_true (by omega),
        Bool.true_and, h]
      cases hj : a.testBit j.val <;> simp [Nat.testBit_xor, b, hj]
    exact Or.inl (ih e)

private theorem cutBound (f : I ≃ V) (m a n : ℕ) (hm : Avoid H f m)
    (hc : small n (mono a &&& (18446744073709551615 ^^^ m))) :
    ∃ A, (H.edgeFinset \ cutEdges H A).card ≤ n := by
  obtain ⟨R,c,r⟩ := cover hc
  let A := Finset.univ.filter fun i : I ↦ a.testBit i.val
  let g := fun x : ℕ ↦ s(f (digit (x/8)), f (digit x))
  refine ⟨A.image f, le_trans ?_ ((Finset.card_image_le (s := R) (f := g)).trans c)⟩
  have aux (i j : I) (l : i < j) (adj : H.Adj (f i) (f j)) (he : i ∈ A ↔ j ∈ A) :
      s(f i, f j) ∈ R.image g := by
    refine Finset.mem_image.mpr ⟨pos i j,r _ ?_,by
      simp only [g, (decodePos i j l).1, (decodePos i j l).2]⟩
    have u : ∀ i j : I, i < j → upper.testBit (pos i j) = true := by decide +kernel
    have b : (18446744073709551615 : ℕ).testBit (pos i j) = true := by
      rw [show 18446744073709551615 = 2^64-1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by unfold pos; omega)
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have e : pos i j = 8*i.val+j.val := by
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

private def tri (i j k : I) := edge i j ||| edge i k ||| edge j k
private def checkPack : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, m, w =>
    let t := tri (digit w) (digit (w/8)) (digit (w/64))
    (m &&& t == t) && checkPack n (m ^^^ t) (w/512)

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
    let j := digit (w/8)
    let k := digit (w/64)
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
    have : max i.val j.val < 8 := max_lt i.isLt j.isLt
    have : max x.val y.val < 8 := max_lt x.isLt y.isLt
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

-- A state is a word of up to thirteen six-bit pairs. Rebuild its missing
-- edge mask under the supplied labelling. The empty suffix contributes zero.
private def mask (p : I → I) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => if w == 0 then 0 else
    edge (p (digit w)) (p (digit (w/8))) ||| mask p n (w/64)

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

private def perm (p : ℕ) (i : I) := digit (p >>> (3*i.val))
private def inverse (p q : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (perm q (perm p (digit n))).val == n && inverse p q n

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

private def state (table idx : ℕ) := (table >>> (78*idx)) % 302231454903657293676544
private def Valid (k table idx : ℕ) :=
  ∀ f : I ≃ V, Avoid H f (mask id 13 (state table idx)) → Alternative H k

-- Codes 0..127 give the cut, larger codes give
-- the destination index and two mutually inverse vertex maps.
private def jump (k table idx m z : ℕ) : Bool :=
  if z < 128 then
    small (2*k-2) (mono z &&& (18446744073709551615 ^^^ m))
  else
    let j := z % 2048
    let p := z / 2048
    let b := mask (perm p) 13 (state table j)
    j < idx && inverse p (p / 16777216) 8 && (m &&& b == b)

private theorem jumpSound {k table idx m z : ℕ}
    (prev : ∀ j < idx, Valid H k table j) (f : I ≃ V) (hm : Avoid H f m)
    (h : jump k table idx m z) : Alternative H k := by
  unfold jump at h
  split at h
  · exact Or.inl (cutBound H f m z _ hm h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  let p := perm (z / 2048)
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

-- Each continuation stores both endpoints followed by its jump code.
private def checkEdges (k table idx m w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, known => checkPack k known w
  | n+1, r, known =>
    let e := edge (digit r) (digit (r/8))
    jump k table idx (m ||| e) (r/64 % 576460752303423488) &&
      checkEdges k table idx m w n (r >>> 65) (known ||| e)

private theorem edgesSound {k table idx m w n r known : ℕ}
    (prev : ∀ j < idx, Valid H k table j) (f : I ≃ V) (hm : Avoid H f m)
    (hp : Have H f known) (h : checkEdges k table idx m w n r known) : Alternative H k := by
  induction n generalizing r known with
  | zero =>
    obtain ⟨_,ht,c,_⟩ := packSound H f hp (show checkPack k known w from h)
    exact Or.inr (c.trans (card_le_trianglePackingNumber ht))
  | succ n ih =>
    rw [checkEdges, Bool.and_eq_true] at h
    let x := digit r
    let y := digit (r/8)
    by_cases a : H.Adj (f x) (f y)
    · refine ih ?_ h.2
      intro i j b
      rw [Nat.testBit_or, Bool.or_eq_true, edge, Nat.testBit_two_pow, decide_eq_true_eq] at b
      rcases b with b|b
      · exact hp i j b
      rcases posEq b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a
      exact a.symm
    exact jumpSound H prev f (forbid H f m x y hm a) h.1

private def batch (k table stop : ℕ) : ℕ → List ℕ → Bool
  | idx, [] => idx == stop
  | idx, w :: ws =>
    checkEdges k table idx (mask id 13 (state table idx)) w (3*k) (w >>> 54) 0 &&
      batch k table stop (idx+1) ws

private def Prefix (k table stop : ℕ) := ∀ j < stop, Valid H k table j

private theorem start (k table : ℕ) : Prefix H k table 0 := fun _ h ↦ (Nat.not_lt_zero _ h).elim

private theorem advance {k table idx stop : ℕ}
    (prev : Prefix H k table idx) (ws : List ℕ) (h : batch k table stop idx ws) :
    Prefix H k table stop := by
  induction ws generalizing idx with
  | nil =>
    simp only [batch, beq_iff_eq] at h
    exact h ▸ prev
  | cons w ws ih =>
    rw [batch, Bool.and_eq_true] at h
    refine ih ?_ h.2
    intro j l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|e
    · exact fun f hm ↦ edgesSound H prev f hm (fun i j b ↦ by simp at b) h.1
    exact prev j e

private theorem finish {k table idx : ℕ} (f : I ≃ V) (prev : Prefix H k table (idx+1))
    (h : state table idx = 0) : Alternative H k := by
  apply prev idx (Nat.lt_succ_self _) f
  rw [h]
  intro i j _
  rw [show mask id 13 0 = 0 by decide +kernel, Nat.zero_testBit]

-- Each table entry occupies 78 bits. Each witness starts with six slots of
-- nine bits for triples, then 3k slots of 65 bits for tests. The low six
-- bits of each test name the pair. A reference packs an eleven-bit index
-- and two 24-bit maps above those six bits. All fields are low end first.
-- BEGIN CERTIFICATES
private def table3 : ℕ := 0x3e000000000000000035f00000000000000035f3b000000000000035d3be8000000000000002ccfa00000000000003eb33e80000000000035f2ccfa00000000003ed7cd2be8000000003dd7cd2ccfa00000003dd7cd2ccfae40000000f75f34b336b9000000f75f34b336b9e00000fb5d2cef38eae78000035f2ceeb8facb1e00000f75f34b33eb9458000000000f75d2cef3e80000000fb5f2cae3cb900000003dd74b3bcfae4000003ed74b3baf2e7800003ed74b3bae3cb9e00000fb5d2ceebeaac7800003ed74ee3caae69e0003dd6cce3eaae71e30000000035f34b3baf2e4000003ed7cd2cef3ab900003ef75d2cae3eb2e40000fb5f34ef3aea8b9000fb5f34ef3aea8b9e0000003df34b3bcebcb900003ed7cb3bce3caae4003ed7cb3bce3caae7800003ed7cb3bce3ab1e0000000003ed2ceebeb200000003ef74b3bafac8000003ed7cd2ceebeb200003ef7cd2cef3afac80000fbdd74b3bae3eb2000f75f34b3bce3caae40000fbdd7cb338f2ab9000fbdd6cceb8faca2e4003ef75d2ceebc9ae61000fbdd7cb338f2ab9e0003ef75d2ceebc9a87800003ef7cd2ccebeb2e4003ef7cd2cef3af2ab9000fbdd7cb3bcebca2e40fbdd74b3bcebea2c78000fbdd7cd2b8faab1e00fbdd7cb3bce3eaac7803ef75b3bae3eb28b1e00fbdd7cb338faab9c7803ef75f2cce3caae71e00fbdd7cb2be9ac61e3000000003ed2ceebeb2e4000003ed2ceebeb2e71000000035d2ceebeb2e4000003dd2ceebeb2e71000035f2ceeb8facb9c40000f74b3bce3eaae7100000003ed2ceebeb220000003ef74b3bafac8800003ed7cd2ceebeb220000003ed7cb2b8fac8800003ed7cb3bae3eb220003dd7cd3bce3eb2a8800003ed2ceeb8eae71400000000000035b33eb900000000003df2ccf2e40000000035d2cefa6b900000003dd74ce3eaae40000000f74ce3eaae7100000003eb2b8fae51c0000003ef74ce3eb9468000000000034b33afae4000000002cae3eb2e71000000000fab8ea8b1e0000000000003dd63cb900000000003df34af2e40000000000f75f346b9000000000fb5f2c6b1e0000000003cb3baf2c7800000002cae3eb2e71e00000000000d2ceebcb9000000000f2ceebeb2c40000000f75b338facb9000000f34b3bcebcaae40000fbcd2cef3afaca9000fbcd2cef3afaca9e00fb5f34b3bcebeb2a7800003cd2cef3aeae7140000003cd2ccebeaae7100003ef34b33afaab9c40035f34b3bcebeaae7103ed7cd2cef3afaab9c40f7cd2cef3af2ab9c78000000d7cb338faab1e00000fbcb338faab9a7000000003ef75ae3eb284000003dd7cd2cc9ae59000000000b338faab9c4000000003dd3b8eac78000000035f3b8faab1e0000000002cce3eaac78000000034ee3eaae69c00000000b338faab9c78000000b338faab9c78c00000000d2cefa6b9a70000000f75ce3ea2c69e00000000ae3ca2e69e30000000faccfa6b1878a00000f75f3489aa59e30000fbcb3baf26b1878a0000003eae3ca2e69e30000000000035f2cef344000000003ed7cb3bcd100000003ef75f2cef3440000000f75f34b3bcd1000000000facee3eaac40000000f75d3bafaca1000000d7cd2cef3afa440000035f2cce3caae7800000003ef75b33e9a84000003ef7cd2cafac9900003ed7cd2cafa6b9c4003ed7cef38facaaa61000000fbdf34b3bcaa640000f7cd2cef3af2e5100003ef7cd2cef2a99e0003ed7ceeb8faaa2c78000f7cd2cef3af2e51e0000003ef75b338fae5100003dd7cef38f28b9a40000000fb4ee3caae69000000d7cb338faab9c4000003ef75b33e9ae61000035f2cef38faab9c4003ed7cb3bce3eaae7103dd7cd2cef38faab9c40fbdd74eeb8faaa2e7103ef75b3bce3ea2e69c00000fbdd7cd23c9ae69000fbdf34ef3af2ab984003ed2cef38facaae6900003ef75b33e9ac61e0003ef7cd2ccfa6b1a78000000035d3b8faca9e0000003df34b33caa67800003ed7cd2cefac99a00000d7cceb8ea8b9c78000000d6cce3eaae71e00000034ee3caae69e30000035f34b2a6b9678c00000000fb5ce3ea2a78000000d7cd2b8faab1e00000d7cb3bce3eaac78000035f2cce3eaae71e00035f34ef3aea8b9c78000034b3bcebcaae61e0000003dd7cd23caa67800003ef75f34cfa899a00000f7cd3bcebea2a70000fb4b3bce3eb2aa9e00035f34ef3af28b9a78000000fb4b3be9ae69c00000fbdf3b8f2ab9a70000fbdf34cebea2e69c0000003ef738fa8b9c6800003ed7cae3ea2e69c0000003dd6b8f28b9c7800003ef7cb23e9ac69c0003ed74b3bce26b9a78000034b3bcebaa2e71e00000d2cee3caae69e30000f2cef38f2ab9a78c00000035b3bafacb9c6000003df34b3bcaae7160003ef34b33e9ac69e28035f2cef3af28b9a78c0000003dd6ccfa6b9c6000003ef34b2be9ae69c0003ef34b3bcebab147800003dd7cd23eaae71600000f2cef3af28b1a78000f6cef38faca2c69e00f75b3bce3eb28b1a78034b3bce3eb2ab9c69e00fb5d338faa9ae69878035b3bce3eb28b9a78c00f34ef3afacaaa61e30000000f75d33e9ae69800000f75f34cfa8b9a5800003dd2cef38eac51e0003ed7cb3bce3cb9468000035f2cef38eae71400000f75d33e9ae61e28000035f2ccfa6a9878c0003dd7cee3c9ac61e28000000fb38fa8b1a78a00000fbdae3ea2c69e3000003ef75af28b9678800000d7cb23c9ae69e30000d7ceeb8f28b9a78c0003df3bce3aa2c69e30000f7cb3bce26b1a78c0003cceb8f2aa2e69e30000f7cd3bceb8a9478c00034b3bae3eb2ab1e08
private theorem block3_12 : Prefix H 3 table3 12 :=
  advance H (start H 3 table3) [
    0x3cf800000000000023fa0000000000001d35000000000000079100000000000003c6800000000000029c200000000000011d10000000000000e8c000000000000047400000007d622d0,
    0x36b000000000000013460000000000000b9a00000000000006d080000000000002e640000000000002b500000000000000ba000000000000006cc0000000000000554000000058232d0,
    0x6cd40000000000002e680000000000000f2c000000000000078d00000000000006c8400000000000036405c1f2ad0b8f800582e0dd54c5c7c002800000000000003c200000003435908,
    0x63d400000000000031c6000000000000137200000000000006d50000000000000364400000000000027400000000000000d9800000000000009a800000000000004b200000006aa3088,
    0x36f80000000000001b5800000000000012fa0000000000000cd900000000000004b6400000000000031d000000000000019a000000000000006cc00000000000004b200000007cac0c8,
    0x55d000000000000022d800000000000018f10000000000000cb08000000000000664400000000000031d000000000000015600000000000000aa800000000000006320000000686c088,
    0x4df7eae223eae22002f7af71037e7102012bd7b501bf28c100756f1d286eec28002675f110efd034400d0000000000000135800000000000009a84eb115e878ad00020000000543d6c8,
    0x55d359d9427d594003580000000000000573f1ea88f1ea8800b1ea5f813f9414806680000000000002ad3ecc8b1e6a5a000e1f5ac44ef0b11002c00000000000005540000000585a1a3,
    0x6f5c446f5c44006cc0000000000001d640000000000000f2a000000000000078d00000000000003a640000000000000e513d59919dea100198000000000000074800000000000003c200000006699150,
    0x5fa260ebe260808d7d9886bcd486804797cc0a7a7a0a60234de3342dd581900f95dda80ddd460806abe710a7e32b0803f3abe4453e343401a1ddc08ddc4a8b00f85cf82a4dc529806800000006abc3a0,
    0x4ecc0000000000002b5600000000000018e900000000000003cc80000000000001e440000000000000f6000000000000015980000000000000ca800000000000006320000000662b288,
    0x32f800000000000026fa0000000000001cb40000000000000e5de9eb40df334080aac00000000000026e535e98335e98202a200000000000009bc800000000000072c40000007af45f1] (by decide +kernel)

private theorem block3_24 : Prefix H 3 table3 24 :=
  advance H (block3_12 H) [
    0x5aa80000000000002e4400000000000017290000000000000b4cfd518c7d518c00a474bda067b9a040341a57c22fdd08401980000000000000b4800000000000005c2000000054620c8,
    0x35f800000000000012e8000000000000197200000000000006b100000000000006587cd432bd9902c0670000000000000197000000000000006b035a53c1ae7c8000200000007c211a2,
    0x27d00000000000001cd600000000000009ea000000000000062d0000000000000656400000000000032e00000000000000e60000000000000072c00000000000002720000000682b4c8,
    0x5f9c446bdc4400ed57b1e232b1f2006b400000000000016a1dec681dec68101b800000000000005aa359da227d5a2000c137153373e50802d80000000000000b4839a91d1b370d00b200000006a1a108,
    0x49b000000000000034d600000000000016630000000000000b356aa7643fa2a400f6800000000000034c3ac5cb0fea62003d90000000000000d340000000000000598000000056a3360,
    0x7d5c447d5c44010ec0000000000002cc7ace8b13ea5a003e1f62c58ef531001ac80000000000005947eb1a07eb1a04067000000000000016589ab1ca5af80b01681f90ae6a819d809200000007623288,
    0x2ef80000000000001d460000000000001b390000000000000a7880000000000002e4400000000000017400000000000000d980000000000000748000000000000053200000007c63088,
    0x5cd00000000000001d5600000000000018f100000000000006d0800000000000036440000000000002e500000000000000d98000000000000074800000000000005c20000000686b088,
    0x59f400000000000036780000000000001cac0000000000000d95800000000000059440000000000002d5000000000000016580000000000000b4800000000000005c200000007b2b088,
    0x66d40000000000002e4400000000000016990000000000000b3800000000000005aa00000000000002cc000000000000016580000000000000b4800000000000005c200000006a220c8,
    0x5cd0000000000000355600000000000019910000000000000c7800000000000005ca0000000000000334000000000000019980000000000000d4800000000000005c20000000682b088,
    0x7d63447d6344016d40000000000002e35ebc8c1e635a00561f15c58ee6350028cf8a9cc7531ac014477b1a237b1a2009e00000000000001728f66688f35688025000000000000005c200000006a210d1] (by decide +kernel)

private theorem block3_36 : Prefix H 3 table3 36 :=
  advance H (block3_24 H) [
    0x6aebe55c23e89d2007b5f4aca1f4aca005f95a7a5899d3d001b0afa98c6b11ec00d4400000000000035417bd023a7748402d80000000000000d487561787362cc00620000000745a108,
    0x59cc0000000000000ce5f3aa11f455900362b93f087ba948030d000000000000059a75ee02afce02804500000000000001660f9c541f94ac10028739415fa589900820000000442919a,
    0x7d40000000000001b440000000000000b9900000000000005d8000000000000027a000000000000017400000000000000d9800000000000004e8000000000000027200000006a220c8,
    0x77a5447ae644019ef7ae2237ae2200c67bd88b1bd85a006b100000000000005cc80000000000002e440000000000001771e57815ddd0140158f33342f5681900883f6218e3676100d20000000667b088,
    0x7b334479ab4401bf2f993234f53200de9f47511f3b110067bd5f8889f3a880311ef1aa46eac64019cae7d4226eab200c453547b0b5e6300351be318acbd80b00c8646c7c1f1ad40092000000078f4488,
    0x55d000000000000022c60000000000001ab100000000000006d0800000000000036440000000000002ac00000000000000d9800000000000009a800000000000006c200000006863088,
    0x72d400000000000011c60000000000000cf2bbb501bba8c103b500000000000004e4400000000000019c00000000000001c980000000000000e48000000000000033200000006aa3088,
    0x74d7d53323bd15200dc77e68c1af31a003610000000000000e8cdf8a706bca7000d47dd102fdd03280de1ee8887ee81a207a8de3342dd581901e8000000000000074200000006a23288,
    0x6bd9885f942c01fab59d3227d53200c45ace8b13ea5a00621faa858fab31001ac800000000000039440000000000001cd00000000000000e58f7210bf7210b00c87b9031fb88898062000000054222c8,
    0x36f800000000000026fa000000000000197500000000000006d100000000000004d680000000000001b420000000000000d9100000000000006cc00000000000004d400000007d622d0,
    0x74d77b19437b194010e7af8c857e8c22086b0000000000000e91000000000000074674bc22e7b822c02400000000000001d1833d4c6a264f901e8000000000000074200000006ae20c8,
    0x74d40000000000001e34e5f8a11ddca004210000000000000798000000000000035a00000000000001ac00000000000001d1800000000000006a800000000000003c2000000042350d0] (by decide +kernel)

private theorem block3_48 : Prefix H 3 table3 48 :=
  advance H (block3_36 H) [
    0x7cac0000000000002e460000000000000da10000000000000e8c800000000000036440000000000002e500000000000000d980000000000000e4800000000000005c200000005623288,
    0x63d400000000000021d7bd8991bd8990093200000000000008756af9504f8d4c00e8400000000000031d135ec2335ec8407e0f63c11ef5842008c000000000000063200000006aa1158,
    0x6bda845f9464025abe6ac23e6ac2011b5ecc8b1e6a5a006219ebc88cef888038cf94acc75717000f475f1322fd13200451aceca13eaca008a0f62788eb570800c83fa90a6b072d00920000000541a308,
    0x69cc00000000000031b400000000000018f10000000000000d30dece5067cd5000f674bc84e7b816811400000000000001a58ef5302f62c19006800000000000006320000000665a108,
    0x79ab287b3328027b3d8f223bd622008d77c6b1197b190046aca1f587d53a0022d5de2645de264026a7d79183cc6b400fc37c6b1197b1900711bc358ccb88cd02287c6215fc607500720000000586b488,
    0x69d40000000000002cc60000000000000af20000000000000b35000000000000059440000000000002ac00000000000000ad80000000000000aa800000000000002b200000006aa3088,
    0x65d7eb1323eb132014e8000000000000116c00000000000008b5f762c47566640108800000000000032d1ee8887ee81a20220f72843f73111010c000000000000065400000006b22158,
    0x7d54647d5a8402af7d8f143bd614014460000000000001c51fa3a11f9d842051c000000000000071a000000000000038c1ec7823deb0840218f63191eb584301085ed418e3dd8101c200000007a23088,
    0x55f40000000000003a580000000000001aba0000000000000d95000000000000055640000000000002e5000000000000015600000000000000e8c00000000000005c200000007aac0c8,
    0x3aac00000000000019b40000000000000ce1000000000000074c8000000000000274400000000000013d00000000000000ce000000000000006cc00000000000002720000000561a308,
    0x55cb5f1306fd130416d40000000000001579dec688dec6880598cfab446b3b4400f47dce207dce2040df1778d03778d0208e80000000000000aa83bbc054b9f0500f2000000054323c8,
    0xbb000000000000015d71ef5112bf9100ba30000000000000175775680f7568082e6800000000000015d33e2ab1aae5c006d1000000000000056c4f4bc1657b1081f40000000342c751] (by decide +kernel)

private theorem block3_60 : Prefix H 3 table3 60 :=
  advance H (block3_48 H) [
    0x59f34459f34402fb378ea237762201767e3ab11d4d59003d1dec681dec681033859f340d9f340810a327ec0676ae041441ac7d02feb10208d8d1d5c15e6ac101a86e6b116f0b15026200000005833088,
    0x6cd40000000000003e460000000000001d220000000000000d8d000000000000074675f1846fd19080c61bd8c23bd8c8406280000000000000e8c00000000000006c200000006a234c8,
    0x7c8c00000000000036340000000000001aa90000000000000d9080000000000006a67dd1a23dd1a200ed00000000000001d180000000000000d4800000000000006c2000000052232d0,
    0x78afccea23d7a22018b5ee88b1ee85a00ca9f66458f352d00630f99d287af428023665dc86a5dc86813c1a57ca0fdd0a006180000000000000f0800000000000007820000000565a108,
    0x66cbd99323cd532016c5f58531f585300ce1b33e1177e84205cc8000000000000664779530779530419e00000000000001998ef4541f54cc102086bdc08df9c2100f2000000064222c8,
    0x7d5c447d5c44034edfb32073b3a041835ee8ca1ee8ca00cf9cef3109eac580570fd1d287cec28031666bcb0a6bd06413c1bc7503bbb1020618f32741f56701022869e90d5f310d00620000000765a108,
    0x79ab447b3344035b3c6b523b5ac201835bba621bc54b00af1dec4c1dec4c105186be340dfa340826a359da067d5a041041ec7903deb1020718ba27c15bd70102287c63547c635400920000000621a160,
    0x2ef8000000000000077a0000000000001c7b00000000000005d5800000000000071e80000000000003a640000000000000ba90000000000000e34000000000000074200000007cbd748,
    0x6f284cef2941828fbcc2b2bd79030147b3ea0b5ace4260a35deb850deb8500455fc5ab07c8c7400b45eea116e0fc4413517b18a99f14a80dd8c509dd5c337402281ca07e9c22bd81120000000563ea88,
    0x78d00000000000003c560000000000001e11fac0d1fac44304187b844cfb9942020a3d99323cd53201141e558b1ddc62008980000000000000f0800000000000007820000000682b088,
    0x6cc80000000000001e340000000000001b210000000000000d4cf51dc474ecc4023440000000000001e600000000000001aa00000000000000d4800000000000003c200000003472108,
    0xba800000000000038b40000000000000ae99ee298d2f29805f08000000000000714400000000000038c00000000000000ad8dd4748dd474805e800000000000002b200000003421151] (by decide +kernel)

private theorem block3_72 : Prefix H 3 table3 72 :=
  advance H (block3_60 H) [
    0x5fa3446be34403bd7d8b323bd54201ad600000000000013b1d7c650bf4650037480000000000004e440000000000002751a57d02fdd1020e98f5c581eb4ac101a85fa10d6be10d037200000006a6b088,
    0x7762c4756664036abe6ac23e6ac201e35f3a8c1f435a00e61f0bca8ece8a806ccf662d4746674036466f4b0ae9d0641b51ecc983e6a9820820fa3541f958c102287ca314fc63a103820000000421a350,
    0x72efc7a943c7a9401246000000000000037900000000000009cc80000000000004e4400000000000027400000000000001c980000000000000e487d1a347c6c6800e2000000046111d9,
    0x7d2b447d2b4403ef00000000000003977e3d511e3d5100d23de54c8de54c803717cd5307ccd8802467e95a23e95a200f400000000000001c980000000000000e484f4a78637a700252000000078e20c8,
    0x59f400000000000019b40000000000000ce1fac688fac68805bc000000000000027a000000000000019c0000000000000165800000000000004e8000000000000027200000007a1a108,
    0x6cd400000000000009f400000000000009590000000000000d9c7d61687d622c029c000000000000016d00000000000000b5800000000000005a800000000000006c200000006a3a0c8,
    0x7d1d447cec44041ec0000000000002e66000000000000077100000000000001b0eed5306ecd88040640000000000002e70000000000000076000000000000003ac00000000000005c200000007633308,
    0x59d00000000000000ad6000000000000077100000000000006d08000000000000364400000000000031d0000000000000075800000000000003a800000000000006320000000686b088,
    0x3cb00000000000000ae600000000000007690000000000000a70800000000000019440000000000001e60000000000000075800000000000003a800000000000003c200000005873088,
    0x7f80000000000003c5600000000000016510000000000000b5c00000000000004bc00000000000002d5000000000000012d80000000000000b4800000000000004b200000007c2b088,
    0x7b9c287b9c28045ac0000000000001ac5f47511f3b110111a00000000000006acfc8cac7c99b0041440000000000001ad00000000000000d60f63c88ef5888086c00000000000003540000000561a310,
    0x7b9c287b9c28046f7d99323cd53202045e558b1ddc6201019fac688fac688069c7b9c08fb9c21034a345eb227795201fc194bcb0fca7200fd899d3d05a7a580308478d5c1afe50018200000007a220c8] (by decide +kernel)

private theorem block3_84 : Prefix H 3 table3 84 :=
  advance H (block3_72 H) [
    0x78f54478f5440478f78cd437561602165a72d5179cd4010a9dec4c8dec4c807f86bd42c5f998803fa355e3227cd5201cc1959cb0fd87200e58f63390eb585804a8794b58737350025200000006429118,
    0x7d63447d6344047ef79532379532023e5a2e5d139cab01221fac688fac688067c6f2a646f2a64033c2f983474f510c1ac1a57ca0fdd0a0061899d3d05a7a58030829ab3c1b33e8035200000007632108,
    0x5ddc285ddc28049afe8d523e563202475bc4cd1b9ae201231fa52d0fa545806dc6f0d4c6ee950036c35f1a22fd1a201cd1743d30f7a54009987953e05a1f5806c8668d9c1ed6b0036200000007431158,
    0x7d2b447d2b44041fbbba223caf2202159ea7311d6729011d10000000000000b9c6f2b286f2b2802cc00000000000002e51f4ac23f4ac840ba0f53981eb3941068800000000000005c200000007c2c088,
    0x78afe8d523e563202165e64e91eace1010aaee2d48ed5d08096d7993347a7388042a7e36343e8d1a015e1ce95a1eb88e00ae80000000000000f080000000000000782000000056b2148,
    0x78d40000000000002b44000000000000139900000000000008f800000000000004ea00000000000002740000000000000159800000000000008e8000000000000047200000006a220c8,
    0x3cb0000000000000356600000000000019910000000000000798000000000000063a0000000000000334000000000000019980000000000000d4800000000000003c200000005833088,
    0xbebb53523b5352027340000000000001d39f74458f742d007d4f8e9c875352c04d47dd1a07dd1a040fd00000000000001d18f15781ea674103e800000000000007420000000343a348,
    0x478fd71623ad2b2023d400000000000011f100000000000008f86be3445fa34401aa357e2227cea2007c1ab9d10fe951003d800000000000008e800000000000004720000000462a188,
    0xbd400000000000005c5f4a991f4a9901339de5650de56500918e9eb285f3328048a6e5e3226ed5202443e3a721d4d4b01411fac688fac68809fc00000000000000b2000000072223a9,
    0x27d000000000000009d600000000000009d10000000000000cb8000000000000027a00000000000000dc000000000000006d800000000000004e800000000000001b20000000682b088,
    0x2daaf99a234f5a2021440000000000000b61fa3a50f9d850080cef19a86eac2c0524400000000000016d00000000000000b5800000000000005a86ea1746e62ac02f200000004459150] (by decide +kernel)

private theorem block3_96 : Prefix H 3 table3 96 :=
  advance H (block3_84 H) [
    0xbd400000000000005d5bd8ca1bd8ca014f10000000000000574fb332879ab280428400000000000015d1aced113ead100c209727c8577708078800000000000002b200000006a61150,
    0x795e44777444054ee7ad6232be3202a65376a9172f190146ad7a8c8bf35080994e8abe42f33a404a47bd6223d8f2201b70feaa11ac5d900db08b5ec876758807ac29abe42b33e403d40000000547b190,
    0x6cac0000000000003635e6ad11eccd1009a90000000000000d90f95e44777444023640000000000003641e57903ddd10208d8f5c581eb4ac1074800000000000006c20000000565a108,
    0x788d4fab22c7972028d40000000000001e390000000000000f1c6be2645fa26403ca255f3223dd52018412add90e6ea900c180000000000000f0800000000000007820000000462a1c8,
    0x77a5447ae6440558f5ed422fca3202a55bc5591bbaa1015daef1aa0f59ca00aac9ca5ec2ce1bc04a466f5322e9d3201b51a5e9913dc99015a0ba3e887bd888078c599ae42bf464030400000003463150,
    0x69dd445ef444058af47d52275ab202c45635f10d7d610155aeeac60ee9d10094cf6a9d0750eac04a475ee222fce2201ed1abea113e55900f60d62ec87f550806cc6aa3e42fa3a40364000000056220d1,
    0x7f800000000000003d600000000000001e3d7c4c8bf44c80a3547af443b3e440576b7ad1837a63402c73f568c1f531a01631d674589f52d00a30c7af283b3e28057640000007c6b519,
    0x7d000000000000003d600000000000001e3fab508faa8c80b197b93847b9384058abe95323e953202a45e65591ebca10151afa5458fa52d00a90f9952c7af1880546400000068ab519,
    0x6f2b446f2b4405bd3dce223dce2202d577bd111a7751016a3bdc588cbcac80b397b93847b9384058aaf59c234e9d202c45f35611f35610155abd6660d397500b10fcd5307ccd880556400000068ab519,
    0x5ef44469dd4405cd2bf3222bf32202e56ecf9111ebd101723bdc588cbcac80b3957d4c455de84059a9d5e6222cfd202cc4d59f10d59f10165a757870873f500b30b567383367c80596400000068ab519,
    0x5f1e40e7ec40811efd73047bd290808e60000000000000eba000000000000078d00000000000003cc40000000000001d33cb5351d176600991000000000000074800000000000003c2000000076b3288,
    0x4ef400000000000023460000000000000b79000000000000067480000000000004e4400000000000019c00000000000000b5800000000000005a8000000000000033200000007a63088] (by decide +kernel)

private theorem block3_108 : Prefix H 3 table3 108 :=
  advance H (block3_96 H) [
    0x1ef80000000000000759ec7911deb11017fbbe3c88cfd8880bf9ef19a86eac2c001cb770aa3732a6000e2000000000000079100000000000003d400000000000002e800000007cf2360,
    0x5dd40cddd981011f6758d0f45c5640345ec4ce1ceae2001f90000000000000674f8d614f675810376400000000000019c1ea7819de129418189d318dc8794b06e800000000000003320000000323d310,
    0x5fa3446be344009d6f990674f4b082f6967c11767c11617acbcbca0cf98a80c39be6c19631f15061c5307dd19437942f32d117e88b1f580251419be6419be60bc8045d9f10d4d785e200000006675888,
    0x79722c797168026b3eacc43eaa16018640000000000001a99de5298de529807186be3445fa34405ea00000000000003541ec7911deb11002d80000000000000d487b1a3873ac680372000000058320c8,
    0x71d79d2b43d711c02c57bc46b1baa63018f2e74750f546700b1578f1a878b52c0118800000000000038d00000000000001c60d63e117f58420bcc6b18e8afac2185e400000006aab110,
    0x3cac0000000000001e35de50d1e97a2009a97d6328d0af5804d0fcd5307ccd8803765f58c1740bd641341f35489f316220dd8dd3344dd095906e800000000000003c20000000565a108,
    0x7d63447d6344039d7c39d43c599a031c5cc7951d9b16018d9fac688fac6880cb87b9c287b9c28065a3d99323cd53201c41e558b1ddc6200e18f54788eb47480bc8755c38735cc805e200000006a220c8,
    0x79ab447b3344020b00000000000002ce7d4a5e1ccab3012b1e5cab0e5cab00aac800000000000059475f190afd184432d00000000000001660d543d85f43580c286aa17c1fa2ac061200000005833288,
    0x7b1e4477ac44036eef716072f2b041b65f58d11f58d1019b9d5f5089f2ac80cf0e74f883f56300646779530779530433614bfa051f5462166078d9c25a3e290c88755c38735cc8062200000007672108,
    0x79ab447b3344058b0000000000000336400000000000019a9f2e298f2e2980cd0f94e4c77715006667774c0b78a8641ee00000000000001998fa3541f958c10c88795a387374680642000000058720c8,
    0x7d2a647d2a64069ebe4e523e4e5203435ee8ca1ee8ca01679f35458f662d00d14f6b1b0788eac06646eee02aeee0283450fe5489ab1e221a18f94741f947410ce827e518d2e6e106820000000745a148,
    0x5fa3446be34404ad518fea1a367c02534a1eee10acfd012a1de54c8de54c80cd869d52c5ef188066a265cd6265cd603341163dd0e9eb40199850e7e850e7e80cc8231ebc16acf8066200000006a1a108] (by decide +kernel)

private theorem block3_120 : Prefix H 3 table3 120 :=
  advance H (block3_108 H) [
    0x47aae42b3e64057e94ddd22559f202a44e6a8f06cdda015f18b766894f7900a9080000000000000f47ea6343ead18031f1bd3131bd654018f000000000000001e800000000000000f200000007422388,
    0x7d1d447cec44054ef58bb21fd54202bb53ea991ace99012b1000000000000036cd99ae42bf46406c47c5ab23c7952034f13ad591a3ea901a70000000000000036c00000000000001b20000000347b188,
    0x59d2ef1a06ef1a041a573ea991ace9900d32000000000000093100000000000004986ef1a06ef1a0419d000000000000016600000000000000b2c7d5a10fd4c6105f200000005634508,
    0x7d63447d6344034ef7953077953041a65f58d11f58d100cf9d674c89f54c80dd0f99d287af4280236779530779530419e1bca585bca83215a09de342d17a1904685dd3065dc38506120000000423b390,
    0x6cd400000000000023c600000000000011d100000000000008f800000000000004ea00000000000002740000000000000159800000000000008e8000000000000047200000006a23088,
    0x7f40000000000003c460000000000001e110000000000000f1c00000000000002da00000000000001ac00000000000000b5800000000000005a8000000000000078200000007a23088,
    0x7ba3287ba328071f40000000000003c477768c17731a01021bba660bb9710080c800000000000078440000000000003c71af8ca17e8ca01c280000000000000f08000000000000078200000007a23288,
    0x6ee2a46ea5640538800000000000016b5af88b17e85a01ca900000000000005b0ef518c6f518c0404400000000000016d00000000000000b5800000000000005a87ba22c7ba16801f2000000052222d0,
    0x7d63447d6344073fbdd1943dd194039fb7e85a1af88b01cf57f5888d63e880d91fcea307d0d6806c87bb3223bb322024b2fd8b11959d9012515a57c85a57c80de829ab3c1b33e806f200000007d63288,
    0x2df800000000000012c7eb8b11d695901bbabdc588cbcac80dd900000000000002d680000000000001ab313d790a3f7100c5100000000000006b000000000000002d600000007c9a318,
    0x2b8800000000000019b40000000000001ab10000000000000670800000000000078440000000000001d600000000000000ad8000000000000074800000000000002b20000000445a188,
    0x7d63447d6344076d400000000000015c40000000000000ad9000000000000075800000000000002ba000000000000019c00000000000000ad8000000000000074800000000000002b200000006a220c8] (by decide +kernel)

private theorem block3_132 : Prefix H 3 table3 132 :=
  advance H (block3_120 H) [
    0x238c00000000000019b5bd8ca1bd8ca01cf1000000000000056cfba3287ba328050477b1a237b1a203be00000000000000ce0000000000000056c00000000000002b20000000621a318,
    0x5fa3446be344078d5ebe2226afa2028c6f5ea11355d9014627aaf087aaf080a2d6f63446f6344074c75f1a22fd1a203a53eb8b11d695901251d157c85e67480de85fa3286be328075200000006a5111a,
    0x4bd66457ba8406dae6e9d22e5dc202ad5f4a991f4a9901e62972ec87775080b0d7b334479ab4407487d8f223bd622024b35687b0af87301611d2aec87ee5080dec4ea978633aac06720000000445915a,
    0x6f2b446f2b4407ad378ea237762203d6762f9911fca901b63f1e548f16ac80ab16ae7443fa54404a65ebd4226abb203540f55e10f55e101a987743d0574e580d4879517873728c0672000000068e20c8,
    0x6be2645fa26407bab573a21fd2a202cb57750b17766201ee9b9f8509bba500b30f762c475666406b4757e2227cea203541739ca0f794a01a98ca57c85e57880d082d1d3c1cece806820000000545a108,
    0x6bda305f8c68064ab57d1827c6b403245af6a117e51901929d5af087f2b080c8c800000000000039440000000000001cc00000000000000e5800000000000007080000000000000382000000054620c8,
    0x5de3445de34407baa67ea2267ea203dc5778ca1778ca01ee999de507a7a500f6cfb918c7b918c07d47aba10fcac6442e41d59887dd83221718faa303faa1190ce87d5111fd488d0672000000054620c8,
    0x6ee540eee54086acfd8ce43ad616035557b87059794321aa2bbc458bbc2d00b94cee9c8653d2c07b4779510f7943442e61ace8873ea1a21720f2bc42eee8110f6c7959c175740c87b40000000662a310,
    0x7b1e4477ac4407cafd8d623ad63203e55eb8b11d695901f22f74458f742d00b94fb322c79a96805c87d8f143bd61403db3ec6721d6b0b01ed1d3d688be66880ff47b1ac0f5ac6087e40000000542b311,
    0x772e44772e440808fdcd423dca3203e55f35611f356101f1abbc298bbc2980f94cf9a346a7c6807c87e8a963e74c403db3e666a1ead0b01651b9ce817bca810f8c795ac0f5746086a40000000466a2d0,
    0x7d2b447d2b44081f379594379594040e9f56a11f55190203af5e508f32ac80f917ad68477958407c6b7ad1837a634040637bc8c1a735a01f21bdac60cf9b100f8cfb11cc75a98c05d4400000078b42d1,
    0x2d1fa43cace407bef28fd05f566043de60000000000000f39d11f587d63600cece88dec2ef1b0067440000000000001e61323e86f2e2c219d8991bc359f1610ce800000000000003c200000007673088] (by decide +kernel)

private theorem block3_144 : Prefix H 3 table3 144 :=
  advance H (block3_132 H) [
    0x7b918c7b918c07bf2fc54635e8b803de60000000000000e51fac688fac6880fbc6f63446f634407dc00000000000001cc00000000000000e5846c7f046c7f00fa82363dc1563f807d200000007833088,
    0x6be3445fa34407bab477a21f9aa203db5a3f4a13bd4a01ee1d1de507e6a500f6cdf918c6bd18c084475f1a22fd1a203f51a3f5113bd5101fa0d635c85f58c810686b1a3c1fac680832000000054210d1,
    0x4dd5645cfa84030ac0000000000002cd533ab82b4f5820c2299abc159fb01060d4cd51c9cfd81030640000000000002cc000000000000016580000000000000b080000000000000582000000056a20c8,
    0x7ba3447ba344086f667d1a263eb403245335e90f2f6101919000000000000071c000000000000039a00000000000001cc00000000000000e580000000000000708000000000000038200000007a220c8,
    0x7d61687d622c058d778e9437761402c7600000000000016510000000000000b5c000000000000059c00000000000002d5000000000000016580000000000000b487aa33873a3a8087200000006a3b088,
    0x4f7264697a6406db25cfa21dde2202c35f585a1f588b016310000000000000b34f9734479734408887caf223bba220443200000000000016510000000000000b387aa33873a3a808720000000585a388,
    0x799d447af444089afc79523c5ab2044c5f47511f3b1102231f33a88f5e8881114f8f54478f5440888400000000000038b20000000000001c510000000000000e387b1a3873ac6808720000000622b311,
    0x7d5c447d5c44081eeee6262eeca8040d7f56a11f55190207ab8f5189ba2e810317cd5847cd58408a6b7b11637b0b4042d3bca8b1bca5a021619f2668d4f7100f8ccf91746a7a8c07c4400000076ab311,
    0x6f61686f622c08bd35e6342fcd18045d7f4ad11f4ad102163deb2a0de98981038ebcb505f8b50081a7e95163e94b403e43e654b1ebc6201f199af4c19af4c110504b9760bbba8088260000000686b318,
    0x2df00000000000001ae73d2f2195ecc009f200000000000005ad000000000000035640000000000001e700000000000000d6000000000000005ac00000000000003c2000000066bc0c8,
    0x7ac00000000000005c400000000000004da00000000000004f480000000000001b840000000000000db200000000000009d1000000000000036c0000000000000274000000056622d0,
    0x7d000000000000003e7ee8d11ee8d1023aa00000000000008f8fba14c7ba14c0198400000000000023e1ee8887ee81a20428f71883f730a1032c000000000000047400000005434398] (by decide +kernel)

private theorem block3_156 : Prefix H 3 table3 156 :=
  advance H (block3_144 H) [
    0x6f2b446f2b4408fcecf9322cf932047d52ee9912ee99023e2ba70999bd2830614c7f1a858be2c08d47cd502fd983281861af81177e81160c20fa3a42f9d81111ac47f1a158be0c88d40000000662a310,
    0x78c00000000000005d5e57911ddd11023da000000000000056c8000000000000074400000000000015d13dc117a5e1160be0000000000000056c00000000000000740000000461a350,
    0x7d2b447d2b4408f8f5ed422fca32048d5e6a991ecc99023e2d3a2e8bce5180514fb322c79a96801086f6b1833e6c4008b35f4741573a300451f66443f350d1021057d1c255c68c811400000005463310,
    0x7d63447d6344092f77ae2237ae220496bf3b111f475102423fa3468f8d8d0051cf7a214fa666103da7789917715c441461de881be899940f68f5e444f30ad102305ed62267c588811600000007a75118,
    0x7cec447d1d44053fbdce143dce14039d600000000000016510000000000000b5c000000000000059c00000000000002d5000000000000016580000000000000b487b195873ac4c027200000007c2b088,
    0x7d2a647d2a64094abd99a23cd5a202045f4a8b1f4a5a02529f63c50ef5850080c800000000000039440000000000001cc00000000000000e5800000000000008e80000000000000472000000054620c8,
    0x7d2b447d2b440958fdccc43dca16039d5f58991f589902522bf1710d7a660092d7b99507b8c4c073a6fc5a835e5a8024b3f346c1f236301b11deb888deb888040c7b1a3873ac680272000000046aa2c8,
    0x7d1d447cec4407ace5f9322cdd32036c7e66a91ead1901eaa9ee688d2f6880db1799d447af4440896b7ae2237ae2204b63af6a117e519025a9f33a50f5e850112cfd19a87cac2c08944000000666a31a,
    0x398f76ac2376ac2029b5f568c1f531a01ce9ddaa60dd9b100a6c800000000000039440000000000001cd00000000000000e60000000000000072c7d1a347c6c68028200000003469118,
    0x7d63447d6344097d7ccd523d5a3203d55f58d11f58d102631f744c8f744c812d4fb316879aa2c058875ed406fca3044bd1e5c983e5c9821a60fa3541f958c106c87d1a347c6c68028200000006a6a108,
    0x53ec0000000000000f460000000000000f3900000000000003cc80000000000001e4400000000000029c00000000000001c98000000000000074800000000000003c200000007663088,
    0x66ec0000000000000cf40000000000000f22000000000000078d00000000000006c84000000000000273200000000000013910000000000000ccc00000000000003c2000000076a22c8] (by decide +kernel)

private theorem block3_168 : Prefix H 3 table3 168 :=
  advance H (block3_156 H) [
    0x5ad00000000000001e560000000000001e11000000000000079800000000000005aa00000000000000cc000000000000012d80000000000000b4800000000000003c20000000682b088,
    0x47f00000000000002b680000000000000e790000000000000750800000000000039440000000000001d600000000000000e60000000000000074800000000000003c200000007874088,
    0x5ad000000000000003d60000000000001991000000000000097800000000000005aa0000000000000334000000000000012d80000000000000b4800000000000004b20000000682b088,
    0x7d5c447d5c4409eefeaa323ead4204eb5ee8ca1ee8ca02739f74650f74650137480000000000005a640000000000002d51f57085f5702210d80000000000000b487ba10d7ba10d09a2000000076690d0,
    0x6af00000000000003c460000000000001e3900000000000002f0800000000000017440000000000000bc0000000000000159800000000000002e8000000000000017200000007863088,
    0x7d000000000000003c600000000000005e100000000000002ac800000000000017477b1a237b1a20506000000000000005e000000000000002e8000000000000017200000006823288,
    0x7d400000000000003c7bd8d11bd8d101c71d7c688bf46880e3480000000000000747d99307cd53044fc1ec5983deaa0227d800000000000000e8000000000000007200000006a63088,
    0x7d62647d62640a2abe95323e9532050c5ee8d11ee8d101ce9fa3a50f9d85008ccfd5a847d546404147d99a07cd5a044fc1eb9903de95020d18fac4c1fac4c109e87d620cfd616104f20000000442a2c8,
    0x72e80000000000002b45f474a1f3b0a00fb90000000000000e54800000000000056440000000000002b5000000000000004e00000000000000e48000000000000013200000007462148,
    0x7cd00000000000003e45f58d11f58d1026f1d7c681bf468113f480000000000006c875f1a22fd1a204fd00000000000001b20fab501faa8c1148800000000000006c200000005234310,
    0x13cc00000000000009f40000000000000369faa8c8fab50814bc6f622c6f61680a5c35ea322fcd4204fd0000000000000035800000000000001a800000000000001320000000663a148,
    0x78d3dc9c23dc9c2050f60000000000000e510000000000000f1c6f63446f634409dc00000000000001cc00000000000000e580000000000000f0800000000000007820000000683b088] (by decide +kernel)

private theorem block3_180 : Prefix H 3 table3 180 :=
  advance H (block3_168 H) [
    0x7d62647d62640a1ebdca323dcd42053b537ad1174ed1028e9d7c650bf4650084cfd5a847d54640a647eb1a23eb1a2052f1af8d117e8d1027e8fab501faa8c1148869e84cdf314182f20000000741a348,
    0x7f800000000000003d600000000000001d10000000000000e9c000000000000065c000000000000032d00000000000001d180000000000000ca8000000000000074200000007c2b088,
    0x7f000000000000003e600000000000001d1fa3a81f9d881147c6f2b40ef2b408a3c359da067d5a0454c1747d02f7b1022a5800000000000000e8000000000000007200000007833088,
    0x5f334469eb440aa8af8f2233f62205535f58d11f58d101e29ba76889bd688151080000000000000747eb1a07eb1a043c51747d02f7b1022a1800000000000000e800000000000000720000000445a148,
    0x6f63446f63440abcfe95a23e95a205547aced113ead102a21dec688dec6880a8cef62646f6264051477b1a077b1a0451e1bd8d03bd8d021518dec4c1dec4c10a287d63447d6344091200000004673088,
    0x6f5c446f5c440accf5ed422fca3205655f58d11f58d102679fac681fac681133c6f5c40ef5c40899c35ed406fca3044cd17e5183af6a021618bba701bba7010b087d63447d634409220000000662a1c8,
    0x7d63447d63440adf77ae2237ae22056ebf58d11f58d102679d7b508bf28c812f4f762c4756664059477ae2077ae2044ce1af6a037e518225e8eec581eaccc10b287d63447d6344093200000007a75088,
    0x7d63447d6344034eae9da066f5a041745f3b023f4748428f9f9ca11f9ca42150c8000000000000664400000000000033400000000000001998f33a81f5e8810a087d6308fd632100e2000000074620c8,
    0x74d0000000000000365600000000000019910000000000000cb8000000000000065a0000000000000334000000000000019980000000000000ca800000000000006c20000000682b088,
    0x5fa3446be3440aaf7dce223dce22054d7af71117e711025290000000000000cacf72ac4752e6409447eb1a23eb1a20587000000000000019680000000000000ca84fab446b3b4408f200000007a2b288,
    0x7ba3447ba344079abd7a223ccea2058c5ee8ca1ee8ca01e29ce5e507e5c50158cfd63447d634405047d7a207ccea0457c1eb9903de95022bd8dec681dec6810ae875350cf8e9c1051200000004419151,
    0x6cc80000000000003635f58d11f58d100cb10000000000000d90fd13a47cab840404400000000000036400000000000001d18fa2741f95701080800000000000006c20000000645a108] (by decide +kernel)

private theorem block3_192 : Prefix H 3 table3 192 :=
  advance H (block3_180 H) [
    0x7ba3447ba3440a1f7cd5a23d99a2054d9a7ad117ccd1011e9d2f6889ee6880e70fd13a47cab8404047eb1a23eb1a2059f1a7ad117ccd100d28fa2741f9570105a87d540cfd598103b200000007a2c288,
    0x7d63447d63440aaec0000000000003c660000000000000e719f3a50d5f850168c800000000000039440000000000003c700000000000000e580000000000000f08000000000000078200000007633288,
    0x7ba3447ba3440b2afccea23d7a2205947f4a991f4a9902d62fab888fab888168d7d622c7d61680aca7c77143b9a9402a33f585a1f588b014d1dec4c1dec4c10a887d620cfd616103b2000000046ab288,
    0x7ba3447ba3440b6f77b19437b19405967f58d11f58d1025faf73508f728c812f55f942c6bd988099c776a983766c404bb2efca11665d90155177e501b32ec10aa86f620cef616103c200000007ab3288,
    0x3cf800000000000025f800000000000016740000000000000795800000000000059440000000000002d5000000000000012d80000000000000b4800000000000003c200000007d2b088,
    0x74b00000000000003a45e5c531e5c53008e10000000000000e8c800000000000066475f1a22fd1a205c5000000000000019a00000000000000ccc0000000000000742000000058222c8,
    0x5f94646bda840a3ceeee02aeee02857c77e4e11af4e1028f20000000000000e4d00000000000007287ea9983ea5c405cb3f545c1f52a302e510000000000000e486bd111df888d0b82000000066a3288,
    0x74a80000000000003a457770857770222be90000000000000e8c80000000000007846e7e1426ee94057c00000000000001d180000000000000f080000000000000742000000054620c8,
    0x7d63447d63440bb8c0000000000003a540000000000001d22faa8c8fab5080acd00000000000007467eb190beb18445d500000000000001d18faa303faa11917280000000000000742000000054234c8,
    0x6bdc445f9c440adabc77223b9aa204cb5eccca1e6aca02de1f1dc50ee6a50132cef518c6f518c08947dd190bdd18445e51eccc85e6ac222de0deb501dea8c10b086f5a10ef4c6105820000000541a308,
    0x77ac447b1e440bdea6bda226bda202c45a5eca13dcca02b617e5c50ce5e5016ecebd18c5f918c07a47bd6047d8f1085ef0fcb8859cbc222dd8f354c1f664c106084f720ce979610302000000074222c8,
    0x5cbc644ddaa40ae8bc77223b9aa205735f58d11f58d102f79d2be887ee88817ccef5a846f546405847eb1a07eb1a045ef1eccc85e6ac222de0deb501dea8c10b085f9c08ebdc2105c20000000721a310] (by decide +kernel)

private theorem block3_204 : Prefix H 3 table3 204 :=
  advance H (block3_192 H) [
    0x598c0000000000002cd40000000000001a6200000000000001ed0000000000000698400000000000034d0000000000000166000000000000001e800000000000000f2000000046aa108,
    0x7b334479ab4402d8bd8f223bd622016b400000000000019a9fac458fac2d00670800000000000047440000000000002350000000000000199800000000000008e800000000000004720000000445a148,
    0x78ac0000000000003a440000000000001f1af35650f666501834f7ac287b1e28034840000000000003a320000000000001e110000000000000e8c0000000000000784000000056622d0,
    0x799d447af4440c2afc7aa23c7aa206147af8ca17e8ca01529f63c50ef5850182cfd62647d626406c4759d90a7d58442a41ec7885deb0223058fac4c1fac4c10d887d6308fd63210c0200000005663088,
    0x7b1e4477ac440b7afccab23d794204cf5f2ae11f44e901ea2d7c650bf46500a94eb3b284fab28054873b3941fb31404bb3f58991f589901b11fac688fac688187c2bf380d993e086d40000000742b311,
    0x7d5c447d5c440bdafe76223e8ea205ec7ee8991ee89902daafac688fac688188d7b322c79a9680b687eb1943eb19406233bd85a1bd88b03111dec2c2dec41918886f610d6f610d0c42000000056a3288,
    0x7d63447d63440bfefe76223e8ea205fc7bd8991bd89902ff2ddd508de2ac817f17995647af2840ae6beb1a07eb1a0462f1bd8983bd89823170fac642fac611188c6f61616f620c8c440000000763211a,
    0x7ba3447ba3440c6b35f1322fd13205fd5f45591f3aa102b9af74650f746501174d9ba644bf26408186f873433f518040b33d2f2195ecc02051f74642f7461111744f4bc1657b1088140000000346c350,
    0x7ba3447ba3440c7f6f993234f532063e8f4ab90b4bd901f11fac681fac681119c6f2a60ef2a6088cc35f1a06fd1a0440d174e98337a98220607a55c15a5ec10f882f7111e948ed082200000007a34088,
    0x78f54478f5440c88e7cd52355e32064553bca91a2f5903222d7a8c8bf35081194eabc644f9aa408c8758fa21fd62204133746b90b7b1902091d578c19f354111905d1ae0adec6088240000000466a310,
    0x7b9c447b9c440c9f6fcd4235ea32064ebdd9911dd9910327bafad08afad081935d6be8447d6a40c98dfb16232b3b2064e4ef5311567e10326a7579888b3f4819313567c43567c40c9680000007af551a,
    0x7cec447d1d440c88fead423eaa3206455f3aa11f455903222f74458f742d01194fb322c79a96808c86f474633e8d8046337a33319766c02311f66443f350d111905e8cc1e5d8b088c40000000466a310] (by decide +kernel)

private theorem block3_208 : Prefix H 3 table3 208 :=
  advance H (block3_204 H) [
    0x67ec445f1e440cbab59da227d5a2064c59fb0a17c78a032e9d63e507f5850192cfb11cc75a98c0ca4759d90a7d584464c1ac7c84feb0223258f62383eb511919487b1119f3a88d0ca2000000054620c8,
    0x69eb445f33440ccae6bda226bda206647a7a8b17cc5a03329d63e507f5850194ceb19e82fac2c0ca466bd10e6bc3446641ac7c84feb0223298d633c25f581919486b191d1fac0d0ca200000005663088,
    0x6bdc445f9c440cdaf57e2227cea2066c7af68c17e31a03369d5ae607f1b1019acead1f02f8d8c0cd4757d1127c2b4466c1ab5c88fe16223358d5a3c45f0b1919a86ad11e1f858d0cd200000005663088,
    0x59de4457f4440ceaec7f2223faa2067476768e14fd1a033a9b1ae7067eb1019ccd8d1f823f58c0ce46c7d11a0fab446741635c8cc7d6223398b1a3c643eb1919c858d11f11f58d0ce200000005663088] (by decide +kernel)

private theorem level3 (f : I ≃ V) : Alternative H 3 :=
  finish H f (block3_208 H) (by decide +kernel)

private def table4 : ℕ := 0x3e000000000000000035f00000000000000035f3b00000000000003dd74ec000000000003dd7cd3b00000000003ed7cb3bcc0000000000000d74efa000000000000000b33e80000000000000faccfa000000000000d7cb33e80000000000fb5f34afa000000000035f2cef3e8000000003dd74b3bcfa000000000fbdd6cce3e80000000d7cd2ceebeb2000000000000d6ccfae4000000000003dd63cb900000000003ef758f2e40000000000f7cd2bcb900000000003dd7cd1ae4000000003ed7cb1ac78000000000034b3baf2e40000000034b3bafacb9000000000035f2cef344000000003eb3b8faab1
private theorem block4_12 : Prefix H 4 table4 12 :=
  advance H (start H 4 table4) [
    0x21f80000000000000d730000000000000735800000000000039c80000000000001e340000000000000e51000000000000079c000000000000035a00000000000001ac00000000000000e5800000000000006a800000000000003c200000f066ab088,
    0x3fa00000000000001f400000000000000f58000000000000078ef716232f2b2000655f5311577a10002a7579888b3f4800113567c43567c40006bd8d1c39d634000735f50e14f7a200029757870873f500010b567383367c8000640000f4e8ab519,
    0x38ea0000000000001e330000000000000731800000000000039c40000000000002ab20000000000000e510000000000000ab8000000000000039a00000000000001cc00000000000000e580000000000000aa8000000000000074200000d46663088,
    0x2afa0000000000001d35fac688fac688005d000000000000074a80000000000002ac5bd70a1bd70a000b10000000000000ab4800000000000055640000000000002ac00000000000001d180000000000000aa8000000000000074200000f56a620c8,
    0x7e80000000000000f2b000000000000079180000000000004ec80000000000001e440000000000001ca900000000000001ec80000000000000f44000000000000274000000000000003d800000000000001e800000000000000f200000d15663088,
    0x7d9ec7911deb11000ebf5cc88ef4a880071fb1ac475ac64003abd71623ad2b2001c4000000000000036100000000000001ec80000000000000f474f5a22f99a20025000000000000003d800000000000001e800000000000000f200000ac58a3288,
    0x2af7dcb911dcb9100163f9d508fa2ac800bd7b9a847b9464003a80000000000002ac5f35611f35610009a0000000000000ab4cf9a346a7c68003840000000000002ab3e666a1ead0b000110000000000000ab0000000000000055400000ed466a310,
    0x3d99323cd53200359f47511f3b11001bbf62cc8ef550800d580000000000001be80000000000000dd4000000000000076200000000000003ad00000000000001da40000000000000db2000000000000065100000000000003a800000000000001b200000b176ab288,
    0x3eb1a23eb1a2003fdf4ad11f4ad1001bcde5650de565000da7d1d447cec44006ef78e9437761400367f56a11f55190017af5e508f32ac800717ad6847795840036b7ad1837a634002e37bc8c1a735a000e1bdac60cf9b10006cfb11cc75a98c001440000f1687e6d1,
    0x3c680000000000001e2b0000000000000f11ef59506f4c4c006c75e5a82fc5a800353f4a8b1f4a5a000e1f32a58f5e310006c800000000000078466bd3066bd30404412e5d82eeea0202180000000000000f08000000000000078200000d0d663088,
    0x23fa0000000000001e3300000000000008f1800000000000047c400000000000015b200000000000011d10000000000000e5c00000000000002ba000000000000038c00000000000000ad800000000000008e800000000000002b200000f46663088,
    0x3f800000000000001fb0000000000000f1580000000000001bab4afa21fba22005340000000000001e390000000000000370800000000000078440000000000003c7000000000000006d80000000000000f0800000000000001b200000ad787b088] (by decide +kernel)

private theorem block4_24 : Prefix H 4 table4 24 :=
  advance H (block4_12 H) [
    0x3f80000000000001e2b0000000000000f11800000000000071e400000000000039520000000000001ca10000000000000e2c8000000000000714400000000000038c00000000000001c980000000000000e48000000000000078200000f0d663088,
    0x3e95a23e95a200669e67511ebd110032bf1ea88f1ea880171fcac2c7d19a800687ad2963d70e400333ec6b11d6b1900011f9d842fa3a1100d877a5217ae608806a3e5610fe8c5440341d69487eb83220198f63581eb58c100087d6308fd63210012000008ce82b088,
    0x3d99a23cd5a2005c60000000000000af2d7c4c8bf44c8019500000000000002b8bcab323bb942006b5bcad11bcad1001f1000000000000056ccf4bc8657b300064400000000000015d00000000000000ad89e9782caf62100c800000000000002b2000008d646a0c8,
    0x3dd1a23dd1a20077b7cc991a7a99003b4fac688fac68801bdfd63447d6344009e75f1a22fd1a200352f4ab90b4bd9000d1fac681fac681013c6f2a60ef2a60809c2e9d3066f530403419d9d02fd990200d87a55c15a5ec100682f7111e948ed008200000f4e83b088,
    0x3ccea23d7a22007d7e3d511e3d51003e39f3548d578c801f54ef2a468bd6400f8b5ea322fcd42004d3aaf1913e6a900261d63e887f5888010cdd1ae42dec64008475ea306fcd40404d1aaf1833e6a820260d63e817f5881010c5d1ae0adec60808400000ac466a310,
    0x3eb1a23eb1a20087dee7111ee7110043dbf3508d7a8c8021afaf444799d44010f2f794234eab200869dd9911dd9910043bafad08afad080215d6be8447d6a40108dfb16232b3b200864ef5311567e10042a7579888b3f4802113567c43567c4010680000fa7af551a,
    0x3eae223eae22007d7f3b111f4751003e3fab508faa8c801f57cea847d156400f8bdd1163dd0b4004d3ecc8b1e6a5a00261bd1d18cfa360012cde8ccc65d9b000947dd110fdd034404d1ecc887e6a1a20260bd1d03cfa161012c5e8cc1e5d8b0809400000ac466a310,
    0x3e800000000000001eb00000000000000f1eeec286f1d2800ec75ee142fce140065373f0a13774a00321d63e507f5850016c80000000000000746e7e10a6ee8440641ac7c84feb02202d800000000000000e8000000000000007200000d0d663088,
    0x3dd1a23dd1a2009d7eccd11e6ad1004e3d3d688be668801f5697b444f734400f8a6afa21ebe22007b5a7aca17ccca003e9d2f6509ee65001f0cd5f283d7c2800f674f590af9984407d1a5ec853dcc2203e0fac2c2fac41900a87d610d7d610d005200000acc6aa108,
    0x37ae2237ae2200a67bd7111bd711004b2d7c688bf46880215697b444f734400f8a6afa21ebe22007b5af8ca17e8ca004299abe507af85001ecfd518c7d518c008474bd90a7b984407c1357c84f5f02203d8faa303faa11901087d5111fd488d008200000cd54620c8,
    0x3cd5a23d99a200ad9f47511f3b1100573f33a88f5e88802b5eeec286f1d28012c73f6142f8f1400953aceca13eaca00421d63e507f5850020cfb11cc75a98c011473f610af8f0440951ac7c84feb0220418f62383eb511902287b1119f3a88d011200000b0e66b088,
    0x3795a23795a200b67a7ad117ccd1005ab9af6889af68802d1ef2a646f2a64016cb58fa21fd622008b5a7a8b17cc5a005a9d63e507f5850022ceb19e82fac2c011466bd10e6bc3440b41ac7c84feb0220458d633c25f581902286b191d1fac0d011200000cd5663088] (by decide +kernel)

private theorem block4_26 : Prefix H 4 table4 26 :=
  advance H (block4_24 H) [
    0x35f1a22fd1a200bd9af71117e711005ebd5f8889f3a8802f1ebda845f9464017ab57d4227cab200bc5af68c17e31a005e9d5ae607f1b1002ecead1f02f8d8c0174757d1127c2b440bc1ab5c88fe162205d8d5a3c45f0b1902e86ad11e1f858d017200000b15663088,
    0x2f8f2233f62200c676779115fd110062bb1fc888fea880311df1ac465ec64018cac6be21afac200c356768e14fd1a00629b1ae7067eb10030cd8d1f823f58c01846c7d11a0fab440c41635c8cc7d6220618b1a3c643eb19030858d11f11f58d018200000cd5663088] (by decide +kernel)

private theorem level4 (f : I ≃ V) : Alternative H 4 :=
  finish H f (block4_26 H) (by decide +kernel)

private def table5 : ℕ := 0x3e00000000000000003ef40000000000000000d7c000000000000000fb5f00000000000000035f3b00000000000003dd74ec000000000000002ccfa
private theorem block5_8 : Prefix H 5 table5 8 :=
  advance H (start H 5 table5) [
    0x1e350000000000000f1a000000000000078ac0000000000003c4600000000000012f100000000000006748000000000000338400000000000025b20000000000001e110000000000000978000000000000033a000000000000019c000000000000012d80000000000000f080000000000000332001a8d0d663088,
    0x3ec00000000000002f9800000000000017ac00000000000003c600000000000015720000000000000a750000000000000178800000000000007b4000000000000156900000000000001ec80000000000000f440000000000000bc000000000000003d800000000000001e800000000000000f200162cd5663088,
    0x1e6ad11eccd10006cfa3a88f9d8880039f99d447af444001ac00000000000031c600000000000019720000000000000cb50000000000000638800000000000031b400000000000018e90000000000000cac80000000000006644000000000000334000000000000019980000000000000ca8000000000000063200162cd5663088,
    0x3ecde5688de56880059ebe3445fa344001aee9da226f5a2000c7bca991bca99000b2d7c4c8bf44c800355d3a644dea640018800000000000007b5af88b17e85a0006900000000000001ec80000000000000f46e9d10e6f434400c000000000000003d800000000000001e800000000000000f200162cd5663088,
    0x167cd1167cd1000ecde5688de56880059e9eb445f3344002ae6bda226bda200147bca991bca99000b2d3d4c8be64c800554d7a644d7a640028b58fa21fd62200035a7a8b17cc5a000a9d63e507f5850000ceb19e82fac2c000466bd10e6bc3440141ac7c84feb0220018d633c25f581900086b191d1fac0d000200162cd5663088,
    0x1af8d117e8d1000ecdeb888deb8880079ebdc445f9c44003afc7aa23c7aa200147bd6a11bd519000f2d7b508bf28c8007578f2a478b5640028bc6b523b5ac200135af68c17e31a000e9f1ac68eceb10004cf8d1d474758c00247c79117c1ab440141e3588bd8d6220098f1a385e86b19004878d11af2358d002200162cd5663088,
    0x1af8d117e8d10012cde3a88ddd88800b9ebdc445f9c44004af57e2227cea200247bc6a91bab1900172d7b508bf28c800956afa844f95640048b56bc21fcac200235af68c17e31a00129d5ae607f1b10008cead1f02f8d8c0044757d1127c2b440241ab5c88fe16220118d5a3c45f0b1900886ad11e1f858d004200162cd5663088,
    0x167cd1167cd1001acbe3c88cfd88800d9d9de4457f444006aec7f2223faa2003477c6b1197b19001b2b3b588abe8c800d558fac445f5640068ac6be21afac2003356768e14fd1a001a9b1ae7067eb1000ccd8d1f823f58c00646c7d11a0fab440341635c8cc7d6220198b1a3c643eb1900c858d11f11f58d006200162cd5663088] (by decide +kernel)

private theorem level5 (f : I ≃ V) : Alternative H 5 :=
  finish H f (block5_8 H) (by decide +kernel)

private def table6 : ℕ := 0x3e
private theorem block6_2 : Prefix H 6 table6 2 :=
  advance H (start H 6 table6) [
    0x1fa00000000000000fb00000000000000be600000000000005eb000000000000037180000000000001bc80000000000000dd400000000000005e200000000000001ed00000000000001dc40000000000000ed200000000000005e100000000000001ec80000000000000f440000000000000bc000000000000003d800000000000001e800000000000000f234362cd5663088,
    0xbe6688d3d688001a59f34459f344000b2f8f2233f622000676779115fd110002bb1fc888fea880011df1ac465ec64000caced622afa320005563eb1117d5900022b1af886beb08000d5f1a3863ec68000c6ced1c29fa340005363e8e10fd5a00021b1ae7067eb10000cd8d1f823f58c00046c7d11a0fab440041635c8cc7d6220018b1a3c643eb19000858d11f11f58d000234362cd5663088] (by decide +kernel)

private theorem level6 (f : I ≃ V) : Alternative H 6 :=
  finish H f (block6_2 H) (by decide +kernel)

-- END CERTIFICATES

theorem dbtl_of_card_eq_eight_of_two_le (hn : Fintype.card V = 8)
    (hp : 2 ≤ trianglePackingNumber H) : DBTLPrep.SatisfiesDBTL H := by
  let f : I ≃ V := Fintype.equivOfCardEq (by rw [hn]; rfl)
  obtain ⟨P,hP,hc⟩ := exists_max_trianglePacking H
  rcases level3 H f with ⟨A,hA⟩ | h3
  · exact ⟨A,P,hP,by omega⟩
  rcases level4 H f with ⟨A,hA⟩ | h4
  · exact ⟨A,P,hP,by omega⟩
  rcases level5 H f with ⟨A,hA⟩ | h5
  · exact ⟨A,P,hP,by omega⟩
  rcases level6 H f with ⟨A,hA⟩ | h6
  · exact ⟨A,P,hP,by omega⟩
  obtain ⟨A,c⟩ := cutBound H f 0 15 12 (by intro i j _; simp) (by decide +kernel)
  exact ⟨A,P,hP,by omega⟩

theorem dbtl_of_card_eq_eight (hn : Fintype.card V = 8)
    (hd : Nat.choose 8 2 < 2 * H.edgeFinset.card) : DBTLPrep.SatisfiesDBTL H := by
  by_cases hp : trianglePackingNumber H ≤ 1
  · rw [← CardSeven.dbtlEqIntegralPrep]
    exact IntegralPrep.dbtl_of_nu_le_one H (by rwa [hn])
      (fun _ h ↦ (card_le_trianglePackingNumber h).trans hp)
  exact dbtl_of_card_eq_eight_of_two_le H hn (by omega)

theorem dbtl_of_card_le_eight (hn : Fintype.card V ≤ 8)
    (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card) : SatisfiesDBTL H := by
  rcases hn.eq_or_lt with h | h
  · exact dbtl_of_card_eq_eight H h (by rwa [h] at hd)
  exact CardSeven.dbtl_of_card_le_seven H (by omega) hd

theorem erdos_167_split_card_le_eight {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (K : Finset W) (hK : K.card ≤ 8)
    (hKc : G.IsClique (K : Set W)) (hIi : G.IsIndepSet (K : Set W)ᶜ) (k : ℕ)
    (hk : ∀ T, SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    SimpleGraph.CanBeMadeTriangleFree G (2 * k) := by
  classical
  exact DBTLPrep.split_graph_tuza_of_dbtl G K hKc hIi
    (fun F _ hd ↦ dbtl_of_card_le_eight F (by rwa [Fintype.card_coe])
      (by rwa [Fintype.card_coe])) k hk

theorem erdos_167_split_card_le_eight_set {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (K : Set W) [Fintype K] (hK : Fintype.card K ≤ 8)
    (hKc : G.IsClique K) (hIi : G.IsIndepSet Kᶜ) (k : ℕ)
    (hk : ∀ T, SimpleGraph.IsTrianglePacking G T → T.card ≤ k) :
    SimpleGraph.CanBeMadeTriangleFree G (2 * k) :=
  erdos_167_split_card_le_eight G K.toFinset (by rwa [Set.toFinset_card])
    (by rwa [Set.coe_toFinset]) (by rwa [Set.coe_toFinset]) k hk

-- 024, 036, 057, 127, 135, 146, 256, 347 leave a perfect matching.
theorem completePacking : 8 ≤ trianglePackingNumber (⊤ : SimpleGraph (Fin 8)) := by
  have avail : Have (⊤ : SimpleGraph I) (Equiv.refl I) upper := by
    change ∀ i j : I, upper.testBit (pos i j) → i ≠ j
    decide +kernel
  obtain ⟨_,h,c,_⟩ := packSound _ _ avail
    (show checkPack 8 upper 0xf1eab4359e8fa33110 by decide +kernel)
  exact c.trans (card_le_trianglePackingNumber h)

-- Two four-cliques and a matching of size three.
def tightGraph : SimpleGraph (Fin 8) :=
  fromRel fun x y ↦ x.val / 4 = y.val / 4 ∨ (x.val < 3 ∧ y.val = x.val + 4)

instance tightDec : DecidableRel tightGraph.Adj := by unfold tightGraph; infer_instance

theorem tightSize : tightGraph.edgeFinset.card = 15 := by decide +kernel

theorem tightDBTL : DBTLPrep.SatisfiesDBTL tightGraph :=
  dbtl_of_card_eq_eight tightGraph rfl (by rw [tightSize]; decide)

private def side (b : Bool) : Finset I :=
  if b then {0,1,2,3} else {4,5,6,7}

private theorem sideOf {s : Finset I} (h : tightGraph.IsNClique 3 s) :
    ∃ b, s ⊆ side b := by
  obtain ⟨i,j,k,a,b,c,rfl⟩ := Finset.card_eq_three.mp h.card_eq
  have all : ∀ x y z : I, tightGraph.Adj x y → tightGraph.Adj x z → tightGraph.Adj y z →
      ∃ d : Bool, x ∈ side d ∧ y ∈ side d ∧ z ∈ side d := by decide +kernel
  obtain ⟨d,x,y,z⟩ := all i j k (h.1 (by simp) (by simp) a)
    (h.1 (by simp) (by simp) b) (h.1 (by simp) (by simp) c)
  exact ⟨d, by simp [Finset.insert_subset_iff, x, y, z]⟩

private theorem tightUpper : trianglePackingNumber tightGraph ≤ 2 := by
  obtain ⟨P,h,c⟩ := exists_max_trianglePacking tightGraph
  let g (s : ↥P) := (sideOf (h.1 s s.property)).choose
  have inj : Function.Injective g := by
    intro x y he
    have sx : x.val ⊆ side (g x) := (sideOf (h.1 x x.property)).choose_spec
    rw [he] at sx
    have sy : y.val ⊆ side (g y) := (sideOf (h.1 y y.property)).choose_spec
    have u := Finset.card_le_card (Finset.union_subset sx sy)
    have size : (side (g y)).card = 4 := by cases g y <;> decide
    by_contra ne
    have l := h.2 x.property y.property (mt Subtype.ext ne)
    have eq := Finset.card_union_add_card_inter x.val y.val
    rw [(h.1 x x.property).card_eq, (h.1 y y.property).card_eq] at eq
    omega
  have l := Fintype.card_le_of_injective g inj
  rwa [Fintype.card_coe, c, Fintype.card_bool] at l

private def same (x y : I) (a b : Bool) : Finset (Sym2 I) :=
  if a = b then {s(x,y)} else ∅

private def inside (i j k l : I) (a b c d : Bool) :=
  same i j a b ∪ same i k a c ∪ same i l a d ∪
  same j k b c ∪ same j l b d ∪ same k l c d

private theorem tightLower (A : Finset I) :
    4 ≤ (tightGraph.edgeFinset \ cutEdges tightGraph A).card := by
  let f (i : I) := decide (i ∈ A)
  let L := inside 0 1 2 3 (f 0) (f 1) (f 2) (f 3)
  let R := inside 4 5 6 7 (f 4) (f 5) (f 6) (f 7)
  have size : ∀ a b c d : Bool, 2 ≤ (inside 0 1 2 3 a b c d).card ∧
      2 ≤ (inside 4 5 6 7 a b c d).card := by decide +kernel
  have l : 2 ≤ L.card := (size _ _ _ _).1
  have r : 2 ≤ R.card := (size _ _ _ _).2
  have sub (x y : I) (h : tightGraph.Adj x y) :
      same x y (f x) (f y) ⊆ tightGraph.edgeFinset \ cutEdges tightGraph A := by
    unfold same
    split
    · rename_i e
      simp only [f, decide_eq_decide] at e
      rw [Finset.singleton_subset_iff, mem_monoEdges_mk_iff]
      tauto
    exact Finset.empty_subset _
  have full (x y : I) : same x y (f x) (f y) ⊆ same x y true true := by
    simp [same]; tauto
  have sep : Disjoint L R := by
    have d : Disjoint (inside 0 1 2 3 true true true true)
        (inside 4 5 6 7 true true true true) := by decide +kernel
    apply d.mono <;> dsimp only [L, R, inside] <;> repeat' first | apply Finset.union_subset_union | apply full
  have both : L ∪ R ⊆ tightGraph.edgeFinset \ cutEdges tightGraph A := by
    unfold L R inside
    repeat' first | apply Finset.union_subset | apply sub; decide
  have c := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint sep] at c
  omega

theorem tightPacking : trianglePackingNumber tightGraph = 2 := by
  obtain ⟨A,P,h,c⟩ := tightDBTL
  have l := tightLower A
  have u := tightUpper
  have b := card_le_trianglePackingNumber (G := tightGraph) (T := P) h
  omega

theorem tightEveryCut (A : Finset (Fin 8)) :
    2 * trianglePackingNumber tightGraph ≤ (tightGraph.edgeFinset \ cutEdges tightGraph A).card := by
  rw [tightPacking]
  exact tightLower A

end Erdos167.CardEight
