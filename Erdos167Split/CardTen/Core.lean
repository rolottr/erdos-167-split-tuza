namespace Erdos167.CardTen.Cert

abbrev I := Fin 10
def digit (x : Nat) : I := ⟨x % 10, Nat.mod_lt _ (by decide)⟩
def base (n : Nat) := n * (n-1) / 2
def pos (i j : I) :=
  if i.val == j.val then 45 + i.val else base (max i.val j.val) + min i.val j.val
def edge (i j : I) : Nat := 2 ^ pos i j

-- Each intersection clears the lowest remaining bit.
def small : Nat → Nat → Bool
  | 0, m => m == 0
  | n+1, m => small n (m &&& (m-1))

def rows (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rows a n ||| (((if a.testBit n then a else 1023 ^^^ a) &&& (2^n-1)) <<< base n)

def upper : Nat := 35184372088831
def mono (a : Nat) := rows a 10
def avail (m : Nat) := upper &&& (upper ^^^ m)

def tri (i j k : I) := edge i j ||| edge i k ||| edge j k
def checkPack : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, m, w =>
    let t := tri (digit w) (digit (w/10)) (digit (w/100))
    (m &&& t == t) && checkPack n (m ^^^ t) (w/1000)

-- A state stores at most 22 missing pairs as 44 decimal digits.
def mask (p : I → I) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => if w == 0 then 0 else
    edge (p (digit w)) (p (digit (w/10))) ||| mask p n (w/100)

def perm (p : Nat) (i : I) := digit (p / 10^i.val)
def inverse (p q : Nat) : Nat → Bool
  | 0 => true
  | n+1 => (perm q (perm p (digit n))).val == n && inverse p q n

-- Pages hold 24 entries of 147 bits. Forks read page bits from the low end.
inductive Table where
  | page (w : Nat)
  | fork (l r : Table)

def lookupPage : Table → Nat → Nat
  | .page w, _ => w
  | .fork l r, n => if n % 2 == 0 then lookupPage l (n/2) else lookupPage r (n/2)

def state (table : Table) (idx : Nat) :=
  (lookupPage table (idx/24) >>> (147*(idx%24))) % 178405961588244985132285746181186892047843328

def reserveLeaf (k m q w : Nat) :=
  small (23+q) (avail m) && checkPack (k+q) (avail m) w

-- If all available pairs fit in a pool of size b containing at least
-- 23 present edges, at most b-23 packed triangles can be lost.
theorem reserveLeaf_sound {k m q w nu : Nat} (h : reserveLeaf k m q w)
    (survive : ∀ b n, small b (avail m) → checkPack n (avail m) w →
      n + 23 ≤ nu + b) : k ≤ nu := by
  rw [reserveLeaf, Bool.and_eq_true] at h
  obtain ⟨hc,hp⟩ := h
  have := survive _ _ hc hp
  omega

-- Above 512 the low bit distinguishes reserves from references.
def jump (k : Nat) (table : Table) (idx m z : Nat) : Bool :=
  if z < 512 then
    small (2*k-2) (mono z &&& (upper ^^^ m))
  else if z == 512 then
    small 22 (mono 0 &&& (upper ^^^ m))
  else if z % 2 == 1 then
    reserveLeaf k m (z / 2 % 8) (z / 16)
  else
    let j := z / 2 % 8192
    let p := z / 16384
    let b := mask (perm p) 22 (state table j)
    j < idx && inverse p (p / 10000000000) 10 && (m &&& b == b)

-- Two decimal endpoints followed by a 104-bit jump.
def checkEdges (k : Nat) (table : Table) (idx m w : Nat) : Nat → Nat → Nat → Bool
  | 0, _, known => checkPack k known w
  | n+1, r, known =>
    let e := edge (digit r) (digit (r/10))
    jump k table idx (m ||| e) (r/100 % 20282409603651670423947251286016) &&
      checkEdges k table idx m w n (r / 2028240960365167042394725128601600) (known ||| e)

-- The low 100 bits hold up to ten triples. Higher bits hold the edge slots.
def check (k : Nat) (table : Table) (idx w : Nat) :=
  checkEdges k table idx (mask id 22 (state table idx)) (w % 1267650600228229401496703205376) (3*k) (w >>> 100) 0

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

end Erdos167.CardTen.Cert
