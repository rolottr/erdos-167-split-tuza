namespace Erdos167.CardNine.Cert

abbrev I := Fin 9
def digit (x : Nat) : I := ⟨x % 9, Nat.mod_lt _ (by decide)⟩
def pos (i j : I) := 9 * (min i.val j.val) + max i.val j.val
def edge (i j : I) : Nat := 2 ^ pos i j

-- Each intersection clears the lowest remaining bit.
def small : Nat → Nat → Bool
  | 0, m => m == 0
  | n+1, m => small n (m &&& (m-1))

def rows (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rows a n ||| ((if a.testBit n then a else 511 ^^^ a) <<< (9*n))

def upper : Nat := 2368116566113212692990
def mono (a : Nat) := rows a 9 &&& upper

def tri (i j k : I) := edge i j ||| edge i k ||| edge j k
def checkPack : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, m, w =>
    let t := tri (digit w) (digit (w/9)) (digit (w/81))
    (m &&& t == t) && checkPack n (m ^^^ t) (w/729)

-- A state stores at most 17 missing pairs as 34 base-nine digits.
def mask (p : I → I) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => if w == 0 then 0 else
    edge (p (digit w)) (p (digit (w/9))) ||| mask p n (w/81)

def perm (p : Nat) (i : I) := digit (p / 9^i.val)
def inverse (p q : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (perm q (perm p (digit n))).val == n && inverse p q n

-- Pages hold 32 entries of 108 bits. Forks read page bits from the low end.
inductive Table where
  | page (w : Nat)
  | fork (l r : Table)

def lookupPage : Table → Nat → Nat
  | .page w, _ => w
  | .fork l r, n => if n % 2 == 0 then lookupPage l (n/2) else lookupPage r (n/2)

def state (table : Table) (idx : Nat) :=
  (lookupPage table (idx/32) >>> (108*(idx%32))) % 324518553658426726783156020576256

-- Cuts use codes below 256. Code 256 counts all edges by taking the empty cut.
-- A reference packs a 14-bit index and two base-nine maps checked as inverses.
def jump (k : Nat) (table : Table) (idx m z : Nat) : Bool :=
  if z < 256 then
    small (2*k-2) (mono z &&& (2417851639229258349412351 ^^^ m))
  else if z == 256 then
    small 18 (mono 0 &&& (2417851639229258349412351 ^^^ m))
  else
    let j := z % 16384
    let p := z / 16384
    let b := mask (perm p) 17 (state table j)
    j < idx && inverse p (p / 387420489) 9 && (m &&& b == b)

-- Each edge slot has radix 81 times 2^72. The low two digits are endpoints.
def checkEdges (k : Nat) (table : Table) (idx m w : Nat) : Nat → Nat → Nat → Bool
  | 0, _, known => checkPack k known w
  | n+1, r, known =>
    let e := edge (digit r) (digit (r/9))
    jump k table idx (m ||| e) (r/81 % 4722366482869645213696) &&
      checkEdges k table idx m w n (r / 382511685112441262309376) (known ||| e)

-- The low 80 bits hold up to eight triples. Higher bits hold the edge slots.
def check (k : Nat) (table : Table) (idx w : Nat) :=
  checkEdges k table idx (mask id 17 (state table idx)) (w % 1208925819614629174706176) (3*k) (w >>> 80) 0

def batch (k : Nat) (table : Table) (stop : Nat) : Nat → List Nat → Bool
  | idx, [] => idx == stop
  | idx, w :: ws => check k table idx w && batch k table stop (idx+1) ws

def Block (k : Nat) (table : Table) (lo hi : Nat) :=
  ∀ j, lo ≤ j → j < hi → ∃ w, check k table j w = true

theorem join {k : Nat} {t : Table} {a b c : Nat} (l : Block k t a b)
    (r : Block k t b c) : Block k t a c := by
  intro j hj h
  by_cases e : j < b
  · exact l j hj e
  exact r j (Nat.le_of_not_gt e) h

theorem block {k : Nat} {t : Table} {lo hi : Nat} (ws : List Nat)
    (h : batch k t hi lo ws) : Block k t lo hi := by
  induction ws generalizing lo with
  | nil =>
    simp only [batch, beq_iff_eq] at h
    intro j hj he
    omega
  | cons w ws ih =>
    rw [batch, Bool.and_eq_true] at h
    intro j hj he
    rcases Nat.eq_or_lt_of_le hj with rfl|e
    · exact ⟨w,h.1⟩
    exact ih h.2 j e he

end Erdos167.CardNine.Cert
