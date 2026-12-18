import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep

/-!
# Gluing local cuts and packings across a vertex partition

For a finite graph `H` and a vertex set `S`, `b S` is the least number of edges inside `S`
that one cut of the ambient vertex type leaves monochromatic, and `p S` is the largest size of
an edge-disjoint triangle packing inside `S`. For a partition of the vertex set into blocks,
local cuts and local packings combine: `glue_two` and `glue_blocks` give sufficient numerical
budgets for DBTL, the bipartite-deletion inequality `τ_bip(H) ≤ 2 ν₃(H)`.

The unconditional concrete result is `two_cliques_six`: a graph whose vertex set is two
disjoint six-cliques with at most nine edges between them satisfies DBTL. With four to nine
such edges the graph is strictly dense on twelve vertices. This is one structural family, not
a whole order.

`dbtl_iff_mixed` restates DBTL through the triangles that cross a given bipartition, and
`dbtl_of_blocked_case` and `split_of_blocked_case` reduce DBTL to the graphs on which every
bipartition fails the budget of `glue_two`. These two theorems are conditional: the mixed
packing that they ask for on such a graph is a hypothesis, and no theorem of this module
provides it. The proofs use no external computation.
-/
open Finset SimpleGraph
open Erdos167.DBTLPrep (cutEdges SatisfiesDBTL)

namespace Erdos167.BlockGluing

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

noncomputable section

/-- The edges of `H` with both ends in `S`. -/
def edges (S : Finset V) := H.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- The number of edges of `H` inside `S` that do not cross the cut `(A, Aᶜ)` of the ambient vertex type. A colouring of all vertices, restricted to `S`. -/
def cost (S A : Finset V) := (edges H S \ cutEdges H A).card

/-- `P` is an edge-disjoint triangle packing of `H`, and every triangle of `P` lies in `S`. -/
def LocalPack (S : Finset V) (P : Finset (Finset V)) :=
  H.IsTrianglePacking P ∧ ∀ t ∈ P, t ⊆ S

/-- The least number of edges inside `S` that a cut `(A, Aᶜ)` of the ambient vertex type leaves monochromatic: the minimum over all `A` of `cost H S A`. For `S = univ` this is the bipartite deletion number `τ_bip(H)`. -/
def b (S : Finset V) := sInf {k | ∃ A, cost H S A = k}

/-- The largest size of an edge-disjoint triangle packing of `H` whose triangles all lie in `S`. For `S = univ` this is `ν₃(H)`. -/
def p (S : Finset V) := sSup {k | ∃ P, LocalPack H S P ∧ P.card = k}

/-- Every vertex set `S` has a cut attaining `b H S`. -/
theorem bestCut (S : Finset V) : ∃ A, cost H S A = b H S :=
  Nat.sInf_mem (show {k | ∃ A, cost H S A = k}.Nonempty from ⟨_, ∅, rfl⟩)

/-- Every cut costs at least `b H S` on `S`. -/
theorem cutBound (S A : Finset V) : b H S ≤ cost H S A :=
  Nat.sInf_le (s := {k | ∃ A, cost H S A = k}) ⟨A, rfl⟩

omit [DecidableRel H.Adj] in
/-- Every vertex set `S` has a triangle packing inside `S` of size `p H S`. -/
theorem bestPack (S : Finset V) : ∃ P, LocalPack H S P ∧ P.card = p H S :=
  Nat.sSup_mem (show {k | ∃ P, LocalPack H S P ∧ P.card = k}.Nonempty from
    ⟨_, ∅, ⟨isTrianglePacking_empty H, by simp⟩, rfl⟩)
    ⟨(univ : Finset (Finset V)).card, by rintro k ⟨P, _, rfl⟩; exact card_le_univ P⟩

omit [DecidableRel H.Adj] in
/-- Every triangle packing inside `S` has size at most `p H S`. -/
theorem packBound {S : Finset V} {P : Finset (Finset V)} (h : LocalPack H S P) :
    P.card ≤ p H S :=
  le_csSup (s := {k | ∃ P, LocalPack H S P ∧ P.card = k})
    ⟨(univ : Finset (Finset V)).card, by rintro k ⟨Q, _, rfl⟩; exact card_le_univ Q⟩ ⟨P,h,rfl⟩

/-- `H` satisfies DBTL if and only if `b H univ ≤ 2 * p H univ`, that is, `τ_bip(H) ≤ 2 ν₃(H)`. -/
theorem dbtl_iff : SatisfiesDBTL H ↔ b H univ ≤ 2 * p H univ := by
  have he : edges H univ = H.edgeFinset := by simp [edges]
  constructor
  · rintro ⟨A,P,h,hc⟩
    have hl := cutBound H univ A
    rw [cost, he] at hl
    exact hl.trans (hc.trans (Nat.mul_le_mul_left _ (packBound H ⟨h, fun _ _ => subset_univ _⟩)))
  · intro h
    obtain ⟨A,hA⟩ := bestCut H univ
    obtain ⟨P,hP,hc⟩ := bestPack H univ
    rw [cost,he] at hA
    exact ⟨A,P,hP.1,by omega⟩

/-- A pair is a cut edge of `A` exactly when it is an edge with one end in `A` and the other end outside. -/
theorem cross_mem (A : Finset V) (u v : V) :
    s(u,v) ∈ cutEdges H A ↔ H.Adj u v ∧ ¬ (u ∈ A ↔ v ∈ A) := by
  classical
  simp only [cutEdges, mem_filter, mem_edgeFinset, mem_edgeSet]
  constructor
  · rintro ⟨h,x,y,he,hc⟩
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  · exact fun h => ⟨h.1,u,v,rfl,by tauto⟩

/-- The edges of `H` inside `S ∪ T` with one end in `S` and the other in `T`. For disjoint `S` and `T` these are the edges between them. -/
def links (S T : Finset V) := edges H (S ∪ T) ∩ cutEdges H S

private theorem split_edges {S T : Finset V} (hd : Disjoint S T) :
    edges H (S ∪ T) = (edges H S ∪ edges H T) ∪ links H S T := by
  ext e
  cases e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ S → u ∉ T := fun h => Finset.disjoint_left.mp hd h
    have hv : v ∈ S → v ∉ T := fun h => Finset.disjoint_left.mp hd h
    simp only [links, mem_inter, mem_union, edges, mem_filter, mem_edgeFinset,
      mem_edgeSet, Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, cross_mem]
    tauto

private theorem separate {S T : Finset V} (hd : Disjoint S T) :
    Disjoint (edges H S) (edges H T) ∧
    Disjoint (edges H S ∪ edges H T) (links H S T) := by
  constructor <;> rw [Finset.disjoint_left] <;> intro e <;> cases e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ S → u ∉ T := fun h => Finset.disjoint_left.mp hd h
    have hv : v ∈ S → v ∉ T := fun h => Finset.disjoint_left.mp hd h
    simp only [links, mem_inter, mem_union, edges, mem_filter, mem_edgeFinset,
      mem_edgeSet, Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, cross_mem]
    tauto

/-- For disjoint `S` and `T`, the edges inside `S ∪ T` are the edges inside `S`, the edges inside `T` and the links. -/
theorem edge_sum {S T : Finset V} (hd : Disjoint S T) :
    (edges H (S ∪ T)).card = (edges H S).card + (edges H T).card + (links H S T).card := by
  rw [split_edges H hd, card_union_of_disjoint (separate H hd).2,
    card_union_of_disjoint (separate H hd).1]

private theorem align {S T : Finset V} (hd : Disjoint S T) (A B : Finset V) :
    ∃ C, cost H (S ∪ T) C ≤ cost H S A + cost H T B + (links H S T).card / 2 := by
  let C := (A ∩ S) ∪ (B ∩ T)
  let D := (A ∩ S) ∪ (T \ B)
  let L := links H S T
  have aux (Z : Finset V) (hz : Z = C ∨ Z = D) :
      cost H (S ∪ T) Z ≤ cost H S A + cost H T B + (L \ cutEdges H Z).card := by
    refine le_trans (card_le_card (show edges H (S ∪ T) \ cutEdges H Z ⊆
      (edges H S \ cutEdges H A ∪ (edges H T \ cutEdges H B)) ∪ (L \ cutEdges H Z) from ?_))
      (card_union_le _ _ |>.trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [split_edges H hd]
    intro e he
    rcases mem_union.mp (mem_sdiff.mp he).1 with h | h
    · apply mem_union_left
      cases e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ S → u ∉ T := fun h => Finset.disjoint_left.mp hd h
        have hv : v ∈ S → v ∉ T := fun h => Finset.disjoint_left.mp hd h
        have hn := (mem_sdiff.mp he).2
        rcases hz with rfl | rfl <;>
          simp only [C,D,mem_union,mem_inter,mem_sdiff,cross_mem,edges,mem_filter,
            Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff] at h hn ⊢ <;> grind only
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,(mem_sdiff.mp he).2⟩)
  have he : L \ cutEdges H D = L ∩ cutEdges H C := by
    ext e
    cases e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ S → u ∉ T := fun h => Finset.disjoint_left.mp hd h
      have hv : v ∈ S → v ∉ T := fun h => Finset.disjoint_left.mp hd h
      simp only [L,links,C,D,mem_union,mem_inter,mem_sdiff,cross_mem,edges,mem_filter,
        mem_edgeFinset,mem_edgeSet,Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
      grind only
  have eq := card_sdiff_add_card_inter L (cutEdges H C)
  rw [← he] at eq
  change ∃ Z, cost H (S ∪ T) Z ≤ cost H S A + cost H T B + L.card / 2
  by_cases h : (L \ cutEdges H C).card ≤ L.card / 2
  · exact ⟨C,(aux C (.inl rfl)).trans (by omega)⟩
  · exact ⟨D,(aux D (.inr rfl)).trans (by omega)⟩

/-- For disjoint `S` and `T`: `b H (S ∪ T) ≤ b H S + b H T + ⌊ℓ/2⌋`, where `ℓ` is the number of links. Of the two ways to align a cut of `S` with a cut of `T`, one leaves at most half of the links monochromatic. -/
theorem cut_two {S T : Finset V} (hd : Disjoint S T) :
    b H (S ∪ T) ≤ b H S + b H T + (links H S T).card / 2 := by
  obtain ⟨A,ha⟩ := bestCut H S
  obtain ⟨B,hb⟩ := bestCut H T
  obtain ⟨C,hc⟩ := align H hd A B
  exact (cutBound H _ C).trans (by rwa [ha,hb] at hc)

omit [DecidableRel H.Adj] in
/-- For disjoint `S` and `T`: `p H S + p H T ≤ p H (S ∪ T)`. Two local packings can be united. -/
theorem pack_two {S T : Finset V} (hd : Disjoint S T) :
    p H S + p H T ≤ p H (S ∪ T) := by
  obtain ⟨P,⟨hp,hs⟩,ha⟩ := bestPack H S
  obtain ⟨Q,⟨hq,ht⟩,hb⟩ := bestPack H T
  have sep : ∀ s ∈ P, ∀ t ∈ Q, s ∩ t = ∅ :=
    fun s h t k => disjoint_iff_inter_eq_empty.mp (hd.mono (hs s h) (ht t k))
  have d : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro t h k
    have := sep t h t k
    rw [inter_self] at this
    have hc := (hp.1 _ h).card_eq
    simp [this] at hc
  rw [← ha, ← hb, ← card_union_of_disjoint d]
  apply packBound
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t h
    exact (mem_union.mp h).elim (hp.1 t) (hq.1 t)
  · intro s h t k ne
    rcases mem_union.mp h with h | h <;> rcases mem_union.mp k with k | k
    · exact hp.2 h k ne
    · simp [sep _ h _ k]
    · rw [inter_comm,sep _ k _ h]; simp
    · exact hq.2 h k ne
  · intro t h
    exact (mem_union.mp h).elim (fun k => (hs _ k).trans subset_union_left)
      (fun k => (ht _ k).trans subset_union_right)

/-- If `S` and `T` are disjoint and cover the vertex set, and `b H S + b H T + ⌊ℓ/2⌋ ≤ 2 * (p H S + p H T)` for the number `ℓ` of links, then `H` satisfies DBTL. -/
theorem glue_two {S T : Finset V} (hd : Disjoint S T) (hu : S ∪ T = univ)
    (budget : b H S + b H T + (links H S T).card / 2 ≤ 2 * (p H S + p H T)) :
    SatisfiesDBTL H := by
  rw [dbtl_iff, ← hu]
  exact (cut_two H hd).trans (budget.trans (Nat.mul_le_mul_left _ (pack_two H hd)))

variable {ι : Type*}

/-- For a finite family of pairwise disjoint blocks with union `U`: the local packing numbers add to at most `p H U`, and `2 * b H U + Σ mᵢ ≤ 2 * Σ bᵢ + m(U)`, where `mᵢ` is the number of edges inside block `i` and `m(U)` the number inside `U`. -/
theorem blocks (I : Finset ι) (F : ι → Finset V) (hd : (I : Set ι).PairwiseDisjoint F) :
    (∑ i ∈ I, p H (F i)) ≤ p H (I.biUnion F) ∧
    2 * b H (I.biUnion F) + (∑ i ∈ I, (edges H (F i)).card) ≤
      2 * (∑ i ∈ I, b H (F i)) + (edges H (I.biUnion F)).card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have h := cutBound H ∅ ∅
    have hz : cost H ∅ ∅ = 0 := by
      rw [cost,card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro e
      cases e using Sym2.ind
      simp [edges]
    simp only [sum_empty,biUnion_empty]
    omega
  | @insert i I hi ih =>
    have h := ih (hd.subset (by simp))
    have ds : Disjoint (F i) (I.biUnion F) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd (by simp) (by simp [hj]) (by rintro rfl; contradiction)
    rw [biUnion_insert, sum_insert hi, sum_insert hi, sum_insert hi, edge_sum H ds]
    have h₁ := cut_two H ds
    have h₂ := pack_two H ds
    constructor <;> omega

/-- If the pairwise disjoint blocks cover the vertex set and `Σ bᵢ + ⌊(m − Σ mᵢ)/2⌋ ≤ 2 * Σ pᵢ`, then `H` satisfies DBTL. The difference `m − Σ mᵢ` counts exactly the edges between different blocks. -/
theorem glue_blocks (I : Finset ι) (F : ι → Finset V) (hd : (I : Set ι).PairwiseDisjoint F)
    (hu : I.biUnion F = univ)
    (budget : (∑ i ∈ I, b H (F i)) +
      (H.edgeFinset.card - ∑ i ∈ I, (edges H (F i)).card) / 2 ≤
        2 * (∑ i ∈ I, p H (F i))) : SatisfiesDBTL H := by
  have h := blocks H I F hd
  rw [hu, show edges H univ = H.edgeFinset by simp [edges]] at h
  rw [dbtl_iff]
  omega


/-- Every six-vertex set `S` has `b H S ≤ 6`: a split of `S` into two three-vertex parts leaves at most three pairs inside each part monochromatic. -/
theorem six_cut {S : Finset V} (hs : S.card = 6) : b H S ≤ 6 := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show 3 ≤ S.card by omega)
  have hc' : (S \ A).card = 3 := by rw [card_sdiff_of_subset ha,hs,hc]
  apply (cutBound H S A).trans
  let pairs := fun X : Finset V => X.offDiag.image Sym2.mk.uncurry
  have sub : edges H S \ cutEdges H A ⊆ pairs A ∪ pairs (S \ A) := by
    intro e
    cases e using Sym2.ind with
    | _ u v =>
      simp only [mem_sdiff,edges,mem_filter,mem_edgeFinset,mem_edgeSet,
        Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff,cross_mem]
      rintro ⟨⟨h,hu,hv⟩,hn⟩
      have eq := of_not_not fun hne => hn ⟨h,hne⟩
      have pair (X : Finset V) (x : u ∈ X) (y : v ∈ X) : s(u,v) ∈ pairs X :=
        mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨x,y,h.ne⟩,rfl⟩
      by_cases x : u ∈ A
      · exact mem_union_left _ (pair _ x (eq.mp x))
      · exact mem_union_right _ (pair _ (mem_sdiff.mpr ⟨hu,x⟩)
          (mem_sdiff.mpr ⟨hv,mt eq.mpr x⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  simp only [pairs,Sym2.card_image_offDiag,hc,hc']
  decide

private def pattern : Finset (Finset (Fin 6)) :=
  {{0,1,2},{0,3,4},{1,3,5},{2,4,5}}

private theorem pattern_ok : pattern.card = 4 ∧ (∀ t ∈ pattern, t.card = 3) ∧
    ∀ s ∈ pattern, ∀ t ∈ pattern, s ≠ t → (s ∩ t).card ≤ 1 := by decide +kernel

omit [DecidableRel H.Adj] in
/-- Every six-clique of `H` contains four edge-disjoint triangles, so `4 ≤ p H S`. -/
theorem six_pack {S : Finset V} (hs : H.IsNClique 6 S) : 4 ≤ p H S := by
  let e : Fin 6 ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hs.card_eq])).symm
  let f : Fin 6 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let P := pattern.image (Finset.map f)
  have sub : ∀ t ∈ P, t ⊆ S := by
    intro t ht
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (e i).2
  have size : P.card = 4 :=
    (card_image_of_injective _ (Finset.map_injective f)).trans pattern_ok.1
  rw [← size]
  apply packBound
  refine ⟨⟨?_,?_⟩,sub⟩
  · intro t ht
    refine ⟨hs.isClique.subset (Finset.coe_subset.mpr (sub t ht)),?_⟩
    obtain ⟨s,h,rfl⟩ := mem_image.mp ht
    rw [card_map,pattern_ok.2.1 s h]
  · intro s hs' t ht' hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht'
    rw [← map_inter,card_map]
    exact pattern_ok.2.2 a ha b hb (mt (congrArg (Finset.map f)) hne)

/-- If the vertex set is the union of two disjoint six-cliques `S` and `T` with at most `9` edges between them, then `H` satisfies DBTL. Any set of at most nine such links is allowed. With four to nine links the graph is strictly dense on twelve vertices (`m = 30 + ℓ > 33`). This settles one structural family at order twelve, not the whole order. -/
theorem two_cliques_six {S T : Finset V} (hd : Disjoint S T) (hu : S ∪ T = univ)
    (hs : H.IsNClique 6 S) (ht : H.IsNClique 6 T)
    (hl : (links H S T).card ≤ 9) : SatisfiesDBTL H := by
  apply glue_two H hd hu
  have := six_cut H hs.card_eq
  have := six_cut H ht.card_eq
  have := six_pack H hs
  have := six_pack H ht
  omega

/-- The case of exactly four links between two disjoint six-cliques that cover the vertex set; a special case of `two_cliques_six`. The name keeps the `Mfour` of the validated source, but the hypothesis is four links of any kind and does not require a matching. Two six-cliques joined by a matching of four edges is one instance. -/
theorem two_Ksix_plus_Mfour {S T : Finset V} (hd : Disjoint S T) (hu : S ∪ T = univ)
    (hs : H.IsNClique 6 S) (ht : H.IsNClique 6 T)
    (hl : (links H S T).card = 4) : SatisfiesDBTL H :=
  two_cliques_six H hd hu hs ht (by omega)

/-- Every triangle of `P` shares at most one vertex with every triangle of `Q`. The union of two packings with this property is again a packing. -/
def Compatible (P Q : Finset (Finset V)) : Prop :=
  ∀ s ∈ P, ∀ t ∈ Q, (s ∩ t).card ≤ 1

omit [Fintype V] [DecidableRel H.Adj] in
private theorem append_pack {P Q : Finset (Finset V)}
    (hp : H.IsTrianglePacking P) (hq : H.IsTrianglePacking Q) (hc : Compatible P Q) :
    H.IsTrianglePacking (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
  refine ⟨⟨fun t h => (mem_union.mp h).elim (hp.1 t) (hq.1 t),?_⟩,
    card_union_of_disjoint ?_⟩
  · intro s hs t ht ne
    rcases mem_union.mp hs with h | h <;> rcases mem_union.mp ht with k | k
    · exact hp.2 h k ne
    · exact hc _ h _ k
    · rw [inter_comm]; exact hc _ k _ h
    · exact hq.2 h k ne
  · rw [Finset.disjoint_left]
    intro t h k
    have := hc _ h _ k
    rw [inter_self,(hp.1 _ h).card_eq] at this
    omega

/-- The largest size of a triangle packing inside `S` that is compatible with the packing `R`. -/
def remaining (S : Finset V) (R : Finset (Finset V)) :=
  sSup {k | ∃ P, LocalPack H S P ∧ Compatible R P ∧ P.card = k}

omit [DecidableRel H.Adj] in
private theorem remaining_spec (S : Finset V) (R : Finset (Finset V)) :
    (∃ P, LocalPack H S P ∧ Compatible R P ∧ P.card = remaining H S R) ∧
    ∀ P, LocalPack H S P → Compatible R P → P.card ≤ remaining H S R := by
  let D := {k | ∃ P, LocalPack H S P ∧ Compatible R P ∧ P.card = k}
  have bd : BddAbove D := ⟨p H S,by rintro _ ⟨P,h,_,rfl⟩; exact packBound H h⟩
  have ne : D.Nonempty := ⟨_,∅,⟨isTrianglePacking_empty H,by simp⟩,by simp [Compatible],rfl⟩
  exact ⟨Nat.sSup_mem ne bd, fun P h k => le_csSup bd ⟨P,h,k,rfl⟩⟩

/-- `R` is a triangle packing of `H`, and no triangle of `R` lies entirely in `S` or entirely in `T`. `S` and `T` need not cover the vertex set, so a triangle of `R` may avoid both. -/
def Mixed (S T : Finset V) (R : Finset (Finset V)) : Prop :=
  H.IsTrianglePacking R ∧ ∀ t ∈ R, ¬ t ⊆ S ∧ ¬ t ⊆ T

omit [DecidableRel H.Adj] in
/-- For disjoint `S`, `T` and every triangle packing `R` of `H`: `|R| + remaining H S R + remaining H T R ≤ p H univ`. Packings compatible with `R` inside `S` and inside `T` can be added to `R`. -/
theorem reserve {S T : Finset V} (hd : Disjoint S T)
    {R : Finset (Finset V)} (hr : H.IsTrianglePacking R) :
    R.card + remaining H S R + remaining H T R ≤ p H univ := by
  obtain ⟨P,⟨hp,hs⟩,cp,ep⟩ := (remaining_spec H S R).1
  obtain ⟨Q,⟨hq,ht⟩,cq,eq⟩ := (remaining_spec H T R).1
  obtain ⟨h,e⟩ := append_pack H hr hp cp
  have c : Compatible (R ∪ P) Q := by
    intro s h t k
    rcases mem_union.mp h with h | h
    · exact cq _ h _ k
    · rw [disjoint_iff_inter_eq_empty.mp (hd.mono (hs s h) (ht t k))]
      simp
  obtain ⟨h',e'⟩ := append_pack H h hq c
  rw [← ep,← eq,← e,← e']
  exact packBound H ⟨h',fun _ _ => subset_univ _⟩

/-- For disjoint `S`, `T`: `H` satisfies DBTL if and only if there is a packing `R` of triangles lying in neither `S` nor `T` with `b H univ ≤ 2 * (|R| + remaining H S R + remaining H T R)`. The sides may be empty. `S ∪ T` need not be the whole vertex set; only for a partition does every triangle of `R` meet both sides. -/
theorem dbtl_iff_mixed {S T : Finset V} (hd : Disjoint S T) :
    SatisfiesDBTL H ↔ ∃ R, Mixed H S T R ∧
      b H univ ≤ 2 * (R.card + remaining H S R + remaining H T R) := by
  rw [dbtl_iff]
  constructor
  · intro h
    obtain ⟨P,⟨hp,_⟩,ep⟩ := bestPack H univ
    let A := P.filter (· ⊆ S)
    let B := P.filter (fun t => ¬ t ⊆ S)
    let C := B.filter (· ⊆ T)
    let R := B.filter (fun t => ¬ t ⊆ T)
    have ha : A ⊆ P := filter_subset _ _
    have hb : B ⊆ P := filter_subset _ _
    have hc : C ⊆ P := (filter_subset _ _).trans hb
    have hr : R ⊆ P := (filter_subset _ _).trans hb
    have sub {X} (hx : X ⊆ P) : H.IsTrianglePacking X :=
      ⟨fun t ht => hp.1 _ (hx ht),hp.2.mono (Finset.coe_subset.mpr hx)⟩
    have mix : Mixed H S T R := by
      refine ⟨sub hr,?_⟩
      intro t ht
      obtain ⟨ht',hn⟩ := mem_filter.mp ht
      exact ⟨(mem_filter.mp ht').2,hn⟩
    refine ⟨R,mix,?_⟩
    have ra := (remaining_spec H S R).2 A
      ⟨sub ha,fun _ k => (mem_filter.mp k).2⟩
      (fun t k u l => hp.2 (hr k) (ha l)
        (by rintro rfl; exact (mix.2 _ k).1 (mem_filter.mp l).2))
    have rc := (remaining_spec H T R).2 C
      ⟨sub hc,fun _ k => (mem_filter.mp k).2⟩
      (fun t k u l => hp.2 (hr k) (hc l)
        (by rintro rfl; exact (mix.2 _ k).2 (mem_filter.mp l).2))
    have e : A.card + B.card = P.card := card_filter_add_card_filter_not (· ⊆ S)
    have f : C.card + R.card = B.card := card_filter_add_card_filter_not (· ⊆ T)
    omega
  · rintro ⟨R,hr,h⟩
    exact h.trans (Nat.mul_le_mul_left _ (reserve H hd hr.1))

/-- If `S` and `T` are disjoint, cover the vertex set, satisfy `b ≤ 2 * p` separately, and `⌊ℓ/2⌋ ≤ b H S % 2 + b H T % 2`, then `H` satisfies DBTL. The parity bound is what the two local inequalities leave unused. -/
theorem glue_two_from_dbtl {S T : Finset V} (hd : Disjoint S T) (hu : S ∪ T = univ)
    (hs : b H S ≤ 2 * p H S) (ht : b H T ≤ 2 * p H T)
    (hl : (links H S T).card / 2 ≤ b H S % 2 + b H T % 2) : SatisfiesDBTL H := by
  apply glue_two H hd hu
  omega

/-- Every bipartition of the vertex set into two nonempty parts `S`, `T` fails the budget of `glue_two`: `2 * (p H S + p H T) < b H S + b H T + ⌊ℓ/2⌋`. Both parts are required to be nonempty. A graph that is not blocked satisfies DBTL by `glue_two` on a passing bipartition. -/
def Blocked : Prop :=
  ∀ S T : Finset V, S.Nonempty → T.Nonempty → Disjoint S T → S ∪ T = univ →
    2 * (p H S + p H T) < b H S + b H T + (links H S T).card / 2

/-- Conditional. Assume that whenever `H` is `Blocked`, there are disjoint `S`, `T` covering the vertex set and a mixed packing `R` with `b H univ ≤ 2 * (|R| + remaining H S R + remaining H T R)`. Then `H` satisfies DBTL. For a blocked graph the hypothesis is exactly the witness that `dbtl_iff_mixed` asks for; this theorem does not produce it. -/
theorem dbtl_of_blocked_case
    (hard : Blocked H → ∃ S T : Finset V, Disjoint S T ∧ S ∪ T = univ ∧
      ∃ R, Mixed H S T R ∧ b H univ ≤ 2 * (R.card + remaining H S R + remaining H T R)) :
    SatisfiesDBTL H := by
  by_cases h : Blocked H
  · obtain ⟨_,_,hd,_,hpaid⟩ := hard h
    exact (dbtl_iff_mixed H hd).mpr hpaid
  · unfold Blocked at h
    push Not at h
    obtain ⟨_,_,_,_,hd,hu,hpaid⟩ := h
    exact glue_two H hd hu hpaid

/-- Conditional split-graph reduction. Let `H` have a clique `K` whose complement is independent. Assume that every strictly dense graph `G` on `↥K` that is blocked has a disjoint cover `S`, `T` of `↥K` and a mixed packing with the bound of `dbtl_iff_mixed`. Then `H` can be made triangle-free by deleting at most `2 * k` edges whenever every triangle packing of `H` has at most `k` triangles. `G` is an arbitrary graph on `↥K`, not the subgraph of `H` induced by `K`. The witness is a hypothesis, so this is not an unconditional split-graph theorem. -/
theorem split_of_blocked_case (K : Finset V) (hc : H.IsClique (K : Set V))
    (hi : H.IsIndepSet (K : Set V)ᶜ)
    (hard : ∀ (G : SimpleGraph ↥K) [DecidableRel G.Adj],
      K.card.choose 2 < 2 * G.edgeFinset.card → Blocked G →
      ∃ S T : Finset ↥K, Disjoint S T ∧ S ∪ T = univ ∧
        ∃ R, Mixed G S T R ∧ b G univ ≤ 2 * (R.card + remaining G S R + remaining G T R))
    (k : ℕ) (hk : ∀ P, H.IsTrianglePacking P → P.card ≤ k) :
    H.CanBeMadeTriangleFree (2 * k) :=
  DBTLPrep.split_graph_tuza_of_dbtl H K hc hi
    (fun G _ dense => dbtl_of_blocked_case G (hard G dense)) k hk

end
end Erdos167.BlockGluing
