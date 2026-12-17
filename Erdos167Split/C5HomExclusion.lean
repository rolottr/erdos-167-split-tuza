import Mathlib
import Erdos167Split.Definitions
import Erdos167Split.DBTLPrep

/-!
# Conditional Extension of DBTL for `C_5`-Homomorphic Residues (`k ≥ 12`)

For every graph `H` on `k ≥ 12` vertices with `2 * |E(H)| > C(k, 2)` and every non-empty edge set
`S ⊆ E(H)` such that `H - S` admits a homomorphism to the `5`-cycle `C_5`
(`c5_hom_strict_dbtl_ge_twelve`, which needs no triangle-packing hypothesis), `H` becomes bipartite
by deleting at most `2 * |S| - 1` edges. Hence `DBTLPrep.SatisfiesDBTL H` holds whenever
`|S| ≤ ν_3(H)` (`c5_hom_satisfiesDBTL_ge_twelve`), which forces `|S| = ν_3(H) = τ_3(H)` and
excludes `τ_bip(H) = 2 * ν_3(H)` when `ν_3(H) ≥ 1` (`c5_hom_no_positive_dbtl_tight_ge_twelve`).

`sharpness_eleven` establishes sharpness of the **strict** `2 * |S| - 1` bound only at `k = 11`
(`m = 28, |S| = ν_3 = τ_3 = 4, τ_bip = 8 = 2 * |S|`), not of DBTL itself (DBTL holds at `n = 11`).

We found no prior statement of this lemma. It follows from elementary cuts of a
five-cycle colouring. The hypotheses leave cases open at every order n ≥ 12.
-/

open SimpleGraph Finset
namespace Erdos167.C5HomExclusion

theorem density_iff (k m : ℕ) : k.choose 2 < 2*m ↔ k*(k-1)/4 + 1 ≤ m := by
  rw [Nat.choose_two_right]
  omega

private theorem coarse (a x y z w : ℕ) :
    4*(x*y+y*z+z*w+a*min x w) ≤ (x+y+z+w)^2+a^2 := by
  have sq : 4*((x+z)*(y+w)) ≤ (x+y+z+w)^2 := by
    nlinarith [sq_nonneg ((x:ℤ)+z-(y+w))]
  have m := Nat.mul_le_mul (min_le_left x w) (min_le_right x w)
  have aux (b : ℕ) : 4*a*b ≤ a^2+4*b^2 := by
    nlinarith [sq_nonneg ((a:ℤ)-2*b)]
  linarith [aux (min x w)]

private theorem large (a h : ℕ) (ha : 1 ≤ a) (hk : 12 ≤ 5*a+h)
    (hh : 3 ≤ h) (he : ¬(a = 2 ∧ h = 3)) : 5*a+h ≤ 2*a*h := by
  by_cases h1 : a = 1
  · subst a
    omega
  by_cases h2 : a = 2
  · subst a
    omega
  nlinarith [Nat.mul_le_mul (show 3 ≤ a by omega) hh,
    Nat.mul_le_mul_left (h-3) (show 3 ≤ a by omega)]

private theorem small (a x y z w l : ℕ) (ha : 1 ≤ a)
    (hk : 12 ≤ 5*a+(x+y+z+w)) (hp : 0 < x+y+z+w)
    (hl : l ≤ a*(a+min x w)) (hm : l ≤ (a+y)*(a+z))
    (hs : x+y+z+w ≤ 2 ∨ a = 2 ∧ x+y+z+w = 3) :
    4*(5*a^2+2*a*(x+y+z+w)+(x*y+y*z+z*w)+l) + (5*a+(x+y+z+w)) ≤
      (5*a+(x+y+z+w))^2 := by
  rcases hs with hs | ⟨rfl,hs⟩
  · have hl' : l ≤ a^2 := by
      by_cases hz : min x w = 0
      · simpa [hz, sq] using hl
      rw [show y = 0 by omega, show z = 0 by omega] at hm
      simpa [sq] using hm
    have hh := coarse 0 x y z w
    rcases (show x+y+z+w = 1 ∨ x+y+z+w = 2 by omega) with h | h <;>
      rw [h] at hh ⊢
    · nlinarith [show 3 ≤ a by omega, show x*y+y*z+z*w = 0 by omega]
    · nlinarith [show 2 ≤ a by omega]
  rw [hs]
  have hh := coarse 0 x y z w
  rw [hs] at hh
  by_cases hz : min x w = 0
  · rw [hz] at hl
    omega
  have hy : y+z ≤ 1 := by omega
  have he : x*y+y*z+z*w ≤ 1 := by
    by_cases h0 : y+z = 0
    · simp [show y = 0 by omega, show z = 0 by omega]
    rw [show x = 1 by omega, show w = 1 by omega]
    rcases (show y = 0 ∨ z = 0 by omega) with h | h <;> simp [h] <;> omega
  omega

private theorem arithmetic (a x y z w l : ℕ)
    (hk : 12 ≤ 5*a+(x+y+z+w))
    (hx : l ≤ a*(a+x)) (hw : l ≤ (a+w)*a) (hm : l ≤ (a+y)*(a+z))
    (hp : 0 < l)
    (hd : (5*a+(x+y+z+w))^2 <
      4*(a*(a+x)+(a+x)*(a+y)+(a+y)*(a+z)+(a+z)*(a+w)+(a+w)*a+l)
        + (5*a+(x+y+z+w))) :
    (a = 3 ∨ a = 4) ∧ x+y+z+w = 0 := by
  have ha : 1 ≤ a := by
    by_contra! h
    simp [show a = 0 by omega] at hx
    omega
  have hl : l ≤ a*(a+min x w) := by
    rcases le_total x w with h | h
    · rwa [min_eq_left h]
    rwa [min_eq_right h, mul_comm]
  by_cases h : x+y+z+w = 0
  · have hc := coarse a x y z w
    rw [h] at hc
    refine ⟨?_, h⟩
    by_contra he
    have h5 : 5 ≤ a := by omega
    rw [show x = 0 by omega, show y = 0 by omega, show z = 0 by omega,
      show w = 0 by omega] at hd
    rw [show x = 0 by omega] at hx
    nlinarith
  exfalso
  by_cases hs : x+y+z+w ≤ 2 ∨ a = 2 ∧ x+y+z+w = 3
  · linarith [small a x y z w l ha hk (by omega) hl hm hs]
  linarith [coarse a x y z w, large a (x+y+z+w) ha hk (by omega) (by omega)]

private theorem sizes (n : Fin 5 → ℕ) (k l : ℕ) (hs : ∑ i, n i = k) (hk : 12 ≤ k)
    (hl : ∀ i, l ≤ n i * n (i+1)) (hp : 0 < l)
    (hd : k*(k-1)/4 < (∑ i, n i * n (i+1)) + l) :
    ∃ a : ℕ, (a = 3 ∨ a = 4) ∧ ∀ i, n i = a := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ n univ_nonempty
  have rot (f : Fin 5 → ℕ) :
      ∑ j, f j = f i + (f (i+1) + (f (i+2) + (f (i+3) + f (i+4)))) := by
    rw [← Equiv.sum_comp (Equiv.addLeft i)]
    simp [Fin.sum_univ_succ]
  have hn (j : Fin 5) := Nat.exists_eq_add_of_le (hi (i+j) (mem_univ _))
  obtain ⟨x,hx⟩ := hn 1
  obtain ⟨y,hy⟩ := hn 2
  obtain ⟨z,hz⟩ := hn 3
  obtain ⟨w,hw⟩ := hn 4
  have h1 := hl i
  have h2 := hl (i+4)
  have h3 := hl (i+2)
  rw [rot] at hs hd
  simp only [add_assoc i, show (1:Fin 5)+1 = 2 by decide,
    show (2:Fin 5)+1 = 3 by decide, show (3:Fin 5)+1 = 4 by decide,
    show (4:Fin 5)+1 = 0 by decide, add_zero, hx, hy, hz, hw] at hs hd h1 h2 h3
  have he : k = 5*n i+(x+y+z+w) := by omega
  have he' : k*(k-1)+k = k^2 := by
    rw [← Nat.mul_succ, show (k-1).succ = k by omega, sq]
  have h4 := arithmetic (n i) x y z w l (by omega) h1 h2 h3 hp (by
    rw [← he]
    omega)
  refine ⟨n i,h4.1,fun j ↦ ?_⟩
  have hj : j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 :=
    (by decide : ∀ u v : Fin 5, v = u ∨ v = u+1 ∨ v = u+2 ∨ v = u+3 ∨ v = u+4) i j
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega

variable {V : Type*}

def cycleFive : SimpleGraph (Fin 5) where
  Adj i j := j = i+1 ∨ i = j+1
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨by decide⟩

def IsC5Coloring (F : SimpleGraph V) (c : V → Fin 5) : Prop :=
  ∀ ⦃u v⦄, F.Adj u v → c v = c u+1 ∨ c u = c v+1

def AdmitsC5Hom (F : SimpleGraph V) : Prop := ∃ c, IsC5Coloring F c

theorem isC5Coloring_iff_hom (F : SimpleGraph V) :
    (∃ c, IsC5Coloring F c) ↔ Nonempty (F →g cycleFive) :=
  ⟨fun ⟨c,h⟩ ↦ ⟨⟨c,fun a ↦ h a⟩⟩, fun ⟨f⟩ ↦ ⟨f, fun _ _ a ↦ f.map_rel' a⟩⟩

variable {F H : SimpleGraph V} {c : V → Fin 5}

theorem isC5Coloring_of_quotient
    (h : ∀ i j, (∃ u v, c u = i ∧ c v = j ∧ F.Adj u v) → cycleFive.Adj i j) :
    IsC5Coloring F c :=
  fun u v huv ↦ h _ _ ⟨u,v,rfl,rfl,huv⟩

theorem cliqueFree_three_of_isC5Coloring (hc : IsC5Coloring F c) : F.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨u,v,w,hu,hv,hw,_⟩ := is3Clique_iff.mp ht
  exact (by decide : ∀ i j k : Fin 5, (j = i+1 ∨ i = j+1) → (k = i+1 ∨ i = k+1) →
    (k = j+1 ∨ j = k+1) → False) _ _ _ (hc hu) (hc hv) (hc hw)

theorem cliqueFree_three_of_c5_hom (h : AdmitsC5Hom F) : F.CliqueFree 3 :=
  h.elim fun _ hc ↦ cliqueFree_three_of_isC5Coloring hc

variable {S : Finset (Sym2 V)}

theorem transversal_of_deleteEdges_isC5Coloring {p : ℕ} (hs : ↑S ⊆ H.edgeSet)
    (hc : IsC5Coloring (H.deleteEdges ↑S) c) (hp : S.card ≤ p) :
    H.CanBeMadeTriangleFree p :=
  ⟨S,hs,hp,cliqueFree_three_of_isC5Coloring hc⟩

theorem packing_card_le_of_deleteEdges_isC5Coloring [DecidableEq V] {P : Finset (Finset V)}
    (hs : ↑S ⊆ H.edgeSet) (hc : IsC5Coloring (H.deleteEdges ↑S) c)
    (hP : H.IsTrianglePacking P) : P.card ≤ S.card :=
  card_le_of_isTrianglePacking_and_transversal hP
    (transversal_of_deleteEdges_isC5Coloring hs hc le_rfl)

theorem unique_packed_triangle_of_cover [DecidableEq V] {P : Finset (Finset V)} (hs : ↑S ⊆ H.edgeSet)
    (hc : IsC5Coloring (H.deleteEdges ↑S) c)
    (hP : H.IsTrianglePacking P) (hle : S.card ≤ P.card)
    (u v : V) (he : s(u,v) ∈ S) :
    ∃! t, t ∈ P ∧ u ∈ t ∧ v ∈ t := by
  have huv := H.ne_of_adj (hs he)
  have ex : ∃ t, t ∈ P ∧ u ∈ t ∧ v ∈ t := by
    by_contra hn
    let G := H.deleteEdges {s(u,v)}
    have hg : G.IsTrianglePacking P := by
      refine ⟨fun t ht ↦ ⟨?_,(hP.1 t ht).card_eq⟩,hP.2⟩
      intro x hx y hy hxy
      refine deleteEdges_adj.mpr ⟨(hP.1 t ht).isClique hx hy hxy,fun h ↦ ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hn ⟨t,ht,hx,hy⟩
      exact hn ⟨t,ht,hy,hx⟩
    have hs' : ↑(S.erase s(u,v)) ⊆ G.edgeSet := by
      intro e h
      unfold G
      rw [edgeSet_deleteEdges]
      exact ⟨hs (mem_of_mem_erase h),(mem_erase.mp h).1⟩
    have hc' : IsC5Coloring (G.deleteEdges ↑(S.erase s(u,v))) c := by
      intro x y h
      unfold G at h
      rw [deleteEdges_adj,deleteEdges_adj] at h
      exact hc (deleteEdges_adj.mpr ⟨h.1.1,fun h' ↦ h.2 (mem_erase.mpr ⟨h.1.2,h'⟩)⟩)
    have hh := packing_card_le_of_deleteEdges_isC5Coloring hs' hc' hg
    exact (card_erase_lt_of_mem he).not_ge (hle.trans hh)
  obtain ⟨t,ht,hu,hv⟩ := ex
  refine ⟨t,⟨ht,hu,hv⟩,?_⟩
  rintro t' ⟨ht',hu',hv'⟩
  by_contra hne
  exact (hP.2 ht' ht hne).not_gt (one_lt_card.mpr
    ⟨u,mem_inter.mpr ⟨hu',hu⟩,v,mem_inter.mpr ⟨hv',hv⟩,huv⟩)

variable [Fintype V] [DecidableEq V]

def part (c : V → Fin 5) (i : Fin 5) := univ.filter (fun v ↦ c v = i)
def partSize (c : V → Fin 5) (i : Fin 5) := (part c i).card

omit [DecidableEq V] in
private theorem total (c : V → Fin 5) : ∑ i, partSize c i = Fintype.card V := by
  simp [partSize, part, sum_card_fiberwise_eq_card_filter]

def alt (i j : Fin 5) : Bool := decide (j = i+2 ∨ j = i+4)

theorem chord_crossings (j : Fin 5) :
    (univ.filter fun i : Fin 5 ↦ alt i j ≠ alt i (j+2)).card = 2 := by
  revert j
  decide

private def side (c : V → Fin 5) (i : Fin 5) (U : Finset V) :=
  univ.filter fun v ↦ if c v = i then v ∈ U else alt i (c v) = true

private theorem base (i : Fin 5) (x : V) :
    x ∈ side c i ∅ ↔ alt i (c x) = true := by
  simp [side]
  exact (by decide : ∀ i j, alt i j = true → ¬ j = i) _ _

private def crosses (A : Finset V) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x,y) ∧ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A))

omit [Fintype V] in
private theorem cross (A : Finset V) (x y : V) :
    crosses A s(x,y) ↔ ¬ (x ∈ A ↔ y ∈ A) := by
  constructor
  · rintro ⟨a,b,h,h'⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  exact fun h ↦ ⟨x,y,rfl,by tauto⟩

private noncomputable def cost (F : SimpleGraph V) [DecidableRel F.Adj] (A : Finset V) :=
  (F.edgeFinset \ DBTLPrep.cutEdges F A).card

private theorem mono [DecidableRel F.Adj] {A : Finset V} {x y : V} :
    s(x,y) ∈ F.edgeFinset \ DBTLPrep.cutEdges F A ↔ F.Adj x y ∧ (x ∈ A ↔ y ∈ A) := by
  unfold DBTLPrep.cutEdges
  rw [mem_sdiff,mem_filter,mem_edgeFinset,mem_edgeSet]
  change F.Adj x y ∧ ¬ (F.Adj x y ∧ crosses A s(x,y)) ↔ _
  rw [cross]
  tauto

private theorem sum_cost [DecidableRel F.Adj] (hc : IsC5Coloring F c) :
    ∑ i, cost F (side c i ∅) = F.edgeFinset.card := by
  classical
  have eq (A : Finset V) : cost F A = ∑ e ∈ F.edgeFinset, if crosses A e then 0 else 1 := by
    unfold cost
    have h : F.edgeFinset \ DBTLPrep.cutEdges F A = F.edgeFinset.filter (fun e ↦ ¬ crosses A e) := by
      ext e
      rw [mem_sdiff,DBTLPrep.cutEdges,mem_filter,mem_filter]
      unfold crosses
      exact ⟨fun h ↦ ⟨h.1,fun t ↦ h.2 ⟨h.1,t⟩⟩,fun h ↦ ⟨h.1,fun t ↦ h.2 t.2⟩⟩
    rw [h,card_filter]
    simp
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ F.edgeFinset, 1 := by
      apply sum_congr rfl
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [cross,base]
        exact (by decide : ∀ u v : Fin 5, (v = u+1 ∨ u = v+1) →
          (∑ i, if ¬ (alt i u = true ↔ alt i v = true) then 0 else 1) = 1)
          _ _ (hc (mem_edgeFinset.mp he))
    _ = _ := by simp

theorem five_mul_mono_le_card_of_isC5Coloring [DecidableRel F.Adj]
    (hc : IsC5Coloring F c) :
    ∃ A, 5 * (F.edgeFinset \ DBTLPrep.cutEdges F A).card ≤ F.edgeFinset.card := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j ↦ cost F (side c j ∅)) univ_nonempty
  refine ⟨side c i ∅, ?_⟩
  have h := sum_le_sum hi
  rw [sum_cost hc] at h
  simpa [cost] using h

private theorem split_bound [DecidableRel F.Adj] (hc : IsC5Coloring F c)
    (i : Fin 5) (U : Finset V) (a : ℕ) (h : partSize c (i+1) ≤ a)
    (h' : U = ∅ ∨ partSize c (i+4) ≤ a) :
    cost F (side c i U) ≤ partSize c i * a := by
  let f (x : V) := (part c (if x ∈ U then i+4 else i+1)).image (fun y ↦ s(x,y))
  have sub : F.edgeFinset \ DBTLPrep.cutEdges F (side c i U) ⊆ (part c i).biUnion f := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hadj,heq⟩ := mono.mp he
      have hh := hc hadj
      have aux (u v : V) (hu : c u = i) (hv : c v = i+1 ∨ i = c v+1)
          (he : u ∈ side c i U ↔ v ∈ side c i U) : s(u,v) ∈ (part c i).biUnion f := by
        have hn : c v ≠ i := (by decide : ∀ i j : Fin 5, j = i+1 ∨ i = j+1 → j ≠ i) _ _ hv
        simp [side,hu,hn] at he
        refine mem_biUnion.mpr ⟨u,by simp [part,hu],mem_image.mpr ⟨v,?_,rfl⟩⟩
        simp only [part,mem_filter,mem_univ,true_and,he]
        exact (by decide : ∀ i j : Fin 5, j = i+1 ∨ i = j+1 →
          j = if alt i j = true then i+4 else i+1) _ _ hv
      by_cases hx : c x = i
      · exact aux x y hx (by rwa [hx] at hh) heq
      by_cases hy : c y = i
      · rw [Sym2.eq_swap]
        exact aux y x hy (by rw [hy] at hh; exact hh.symm) heq.symm
      simp [side,hx,hy] at heq
      exact False.elim ((by decide : ∀ i j k : Fin 5, (k = j+1 ∨ j = k+1) →
        j ≠ i → k ≠ i → alt i j = alt i k → False) _ _ _ hh hx hy heq)
  refine (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro x _
  refine card_image_le.trans ?_
  split_ifs with hx
  · exact h'.resolve_left (by rintro rfl; simp at hx)
  exact h

theorem c5_link_cut_bound [DecidableRel F.Adj] (hc : IsC5Coloring F c) :
    ∃ A, ∀ i, (F.edgeFinset \ DBTLPrep.cutEdges F A).card ≤ partSize c i * partSize c (i+1) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j ↦ partSize c j * partSize c (j+1)) univ_nonempty
  exact ⟨_, fun j ↦ (split_bound hc i ∅ _ le_rfl (.inl rfl)).trans (hi j (mem_univ _))⟩

omit [Fintype V] in
private theorem separate (x y u v : V) (h : x ≠ y) (g : u ≠ v) :
    ∃ U : Finset V, ¬ (x ∈ U ↔ y ∈ U) ∧ ¬ (u ∈ U ↔ v ∈ U) := by
  by_cases hx : x = u ∨ x = v
  · exact ⟨{x},by simp; grind⟩
  by_cases hy : y = u ∨ y = v
  · exact ⟨{y},by simp; grind⟩
  exact ⟨{x,u},by simp; grind⟩

private theorem inside (hs : ↑S ⊆ H.edgeSet) (i : Fin 5)
    (e f : Sym2 V) (he : e ∈ S) (hf : f ∈ S)
    (he' : e.map c = s(i,i)) (hf' : f.map c = s(i,i)) :
    ∃ U, crosses (side c i U) e ∧ crosses (side c i U) f := by
  induction e using Sym2.ind with
  | _ x y =>
    induction f using Sym2.ind with
    | _ u v =>
      obtain ⟨U,hU⟩ := separate x y u v (H.ne_of_adj (hs he)) (H.ne_of_adj (hs hf))
      simp at he' hf'
      exact ⟨U, by simpa [cross,side,he'.1,he'.2,hf'.1,hf'.2] using hU⟩

open scoped Classical in
private theorem savings (hs : ↑S ⊆ H.edgeSet) (r : ℕ)
    (hr : r = 1 ∧ 0 < S.card ∨ r = 2 ∧ 8 ≤ S.card) (c : V → Fin 5) :
    ∃ i U, r ≤ (S.filter (crosses (side c i U))).card := by
  by_contra! h
  let D := fun i : Fin 5 ↦ S.filter fun e ↦ e.map c = s(i,i)
  have hd (i : Fin 5) : (D i).card ≤ r-1 := by
    by_contra! h'
    have hpos : 0 < (D i).card := by omega
    obtain ⟨e,he⟩ := card_pos.mp hpos
    obtain ⟨he1,he2⟩ := mem_filter.mp he
    by_cases hr1 : r = 1
    · obtain ⟨U,hU,_⟩ := inside hs i e e he1 he1 he2 he2
      have hh := h i U
      rw [hr1] at hh
      exact (not_lt_of_ge (card_pos.mpr ⟨e,mem_filter.mpr ⟨he1,hU⟩⟩)) hh
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (D i).card by omega)
    obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    obtain ⟨U,hu,hv⟩ := inside hs i a b ha1 hb1 ha2 hb2
    have hh := h i U
    have : 1 < (S.filter (crosses (side c i U))).card :=
      one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha1,hu⟩,b,mem_filter.mpr ⟨hb1,hv⟩,hab⟩
    omega
  let B := fun i ↦ S.filter (crosses (side c i ∅))
  have top : ∑ i, (2*(D i).card+(B i).card) ≤ 5*(3*(r-1)) := by
    calc
      _ ≤ ∑ _i : Fin 5, 3*(r-1) := sum_le_sum fun i _ ↦ by
        have := h i ∅
        have := hd i
        unfold B
        omega
      _ = _ := by simp
  have low : 2*S.card ≤ ∑ i, (2*(D i).card+(B i).card) := by
    simp only [D,B,card_filter,mul_sum,← sum_add_distrib]
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ S, 2 := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro e _
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk,Sym2.eq_iff,or_self,cross,base]
          exact (by decide : ∀ u v : Fin 5, 2 ≤ ∑ i : Fin 5,
            (2*(if u = i ∧ v = i then 1 else 0) +
              if ¬ (alt i u = true ↔ alt i v = true) then 1 else 0)) (c x) (c y)
  omega

variable [DecidableRel H.Adj]

open scoped Classical in
private theorem charge (A : Finset V) [DecidableRel (H.deleteEdges ↑S).Adj] :
    cost H A + (S.filter (crosses A)).card ≤ cost (H.deleteEdges ↑S) A + S.card := by
  let G := H.deleteEdges ↑S
  have sub : H.edgeFinset \ DBTLPrep.cutEdges H A ⊆
      (G.edgeFinset \ DBTLPrep.cutEdges G A) ∪ S.filter (fun e ↦ ¬ crosses A e) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨ha,hb⟩ := mono.mp he
      by_cases h : s(x,y) ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨h,by simpa [cross] using hb⟩)
      exact mem_union_left _ (mono.mpr ⟨deleteEdges_adj.mpr ⟨ha,h⟩,hb⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have h := card_filter_add_card_filter_not (s := S) (crosses A)
  unfold cost
  unfold G at this
  omega

private theorem density_bound (hc : IsC5Coloring (H.deleteEdges ↑S) c) :
    H.edgeFinset.card ≤ (∑ i, partSize c i * partSize c (i+1)) + S.card := by
  classical
  let G := H.deleteEdges ↑S
  have sub : H.edgeFinset ⊆ G.edgeFinset ∪ S := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      by_cases h : s(x,y) ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_edgeFinset.mpr (deleteEdges_adj.mpr ⟨mem_edgeFinset.mp he,h⟩))
  refine ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right ?_ _)
  rw [← sum_cost hc]
  exact sum_le_sum fun i _ ↦ split_bound hc i ∅ _ le_rfl (.inl rfl)

theorem c5_hom_strict_dbtl_ge_twelve (hk : 12 ≤ Fintype.card V)
    (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hs : ↑S ⊆ H.edgeSet) (hc : IsC5Coloring (H.deleteEdges ↑S) c) (hp : 1 ≤ S.card) :
    ∃ A : Finset V, (H.edgeFinset \ DBTLPrep.cutEdges H A).card + 1 ≤ 2 * S.card := by
  classical
  change ∃ A, cost H A + 1 ≤ 2 * S.card
  by_contra! h
  have hl (i : Fin 5) : S.card ≤ partSize c i * partSize c (i+1) := by
    have := split_bound hc i ∅ _ le_rfl (.inl rfl)
    have := charge (H := H) (S := S) (side c i ∅)
    have := h (side c i ∅)
    omega
  have hd' := (density_iff _ _).mp hd
  have hm := density_bound hc
  obtain ⟨a,ha,hcst⟩ := sizes (partSize c) _ _ (total c) hk hl hp (by omega)
  have ht := total c
  simp only [hcst,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm ht hl
  have hr : a*a+1-S.card = 1 ∧ 0 < S.card ∨ a*a+1-S.card = 2 ∧ 8 ≤ S.card := by
    rcases ha with rfl | rfl <;> specialize hl 0 <;>
      rw [← ht] at hd' <;> omega
  obtain ⟨i,U,hu⟩ := savings hs _ hr c
  have hb := split_bound hc i U a (hcst _).le (.inr (hcst _).le)
  rw [hcst] at hb
  have := charge (H := H) (S := S) (side c i U)
  have := h (side c i U)
  omega

variable {P : Finset (Finset V)}

theorem c5_hom_satisfiesDBTL_ge_twelve (hk : 12 ≤ Fintype.card V)
    (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hs : ↑S ⊆ H.edgeSet) (hc : IsC5Coloring (H.deleteEdges ↑S) c)
    (hP : H.IsTrianglePacking P) (hle : S.card ≤ P.card) : DBTLPrep.SatisfiesDBTL H := by
  by_cases he : S = ∅
  · subst S
    exact DBTLPrep.dbtl_of_nu_zero H (by simpa using cliqueFree_three_of_isC5Coloring hc) hd
  obtain ⟨A,hA⟩ := c5_hom_strict_dbtl_ge_twelve hk hd hs hc (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  exact ⟨A,P,hP,by omega⟩

/-- No DBTL-tight graph in this class with `ν_3(H) ≥ 1`: when `k ≥ 12`, `2 * |E(H)| > C(k, 2)`,
`H - S` is `C_5`-colorable, and `P` is a triangle packing with `1 ≤ |P|` and `|S| ≤ |P|`,
we have `|S| = |P| = ν_3(H) = τ_3(H)`, `τ_bip(H) ≤ 2 * |P| - 1`, and `DBTLPrep.SatisfiesDBTL H`. -/
theorem c5_hom_no_positive_dbtl_tight_ge_twelve (hk : 12 ≤ Fintype.card V)
    (hd : (Fintype.card V).choose 2 < 2 * H.edgeFinset.card)
    (hs : ↑S ⊆ H.edgeSet) (hc : IsC5Coloring (H.deleteEdges ↑S) c)
    (hP : H.IsTrianglePacking P) (hp : 1 ≤ P.card) (hle : S.card ≤ P.card) :
    S.card = P.card ∧ P.card = trianglePackingNumber H ∧
    P.card = triangleTransversalNumber H ∧
    (∃ A, (H.edgeFinset \ DBTLPrep.cutEdges H A).card + 1 ≤ 2 * P.card) ∧
    DBTLPrep.SatisfiesDBTL H := by
  have he := packing_card_le_of_deleteEdges_isC5Coloring hs hc hP
  have := card_le_trianglePackingNumber hP
  have := trianglePackingNumber_le_triangleTransversalNumber H
  have : triangleTransversalNumber H ≤ S.card :=
    Nat.sInf_le (transversal_of_deleteEdges_isC5Coloring hs hc le_rfl)
  obtain ⟨A,hA⟩ := c5_hom_strict_dbtl_ge_twelve hk hd hs hc (by omega)
  exact ⟨by omega,by omega,by omega,⟨A,by omega⟩,⟨A,P,hP,by omega⟩⟩

private abbrev X := Fin 11
private def pairs : List (X × X) :=
  [(0,3),(1,4),(2,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6),(0,7),(1,7),
   (2,7),(3,7),(0,8),(3,8),(4,8),(5,8),(0,9),(3,9),(4,9),(5,9),(8,9),
   (0,10),(3,10),(4,10),(5,10),(8,10),(9,10)]
private def pairEdge (p : X × X) := s(p.1,p.2)
private def edges := pairs.map pairEdge
private def sharp := fromEdgeSet (edges.toFinset : Set (Sym2 X))
private def del : Finset (Sym2 X) := {s(0,3),s(8,9),s(8,10),s(9,10)}
private def col : X → Fin 5 := ![2,4,4,2,0,0,3,3,1,1,1]

private theorem sharp_edges [DecidableRel sharp.Adj] : sharp.edgeFinset = edges.toFinset := by
  ext e
  rw [mem_edgeFinset,sharp,edgeSet_fromEdgeSet]
  have h : ∀ e ∈ edges, ¬ e.IsDiag := by decide
  exact ⟨fun h ↦ h.1,fun he ↦ ⟨he,h e (List.mem_toFinset.mp he)⟩⟩

private theorem sharp_bool (a b c d e f g h i j k : Bool) :
    (pairs.countP fun p ↦ ![a,b,c,d,e,f,g,h,i,j,k] p.1 != ![a,b,c,d,e,f,g,h,i,j,k] p.2) ≤ 20 := by
  revert a b c d e f g h i j k
  decide +kernel

private theorem count_cut [DecidableRel sharp.Adj] (A : Finset X) :
    (DBTLPrep.cutEdges sharp A).card =
      pairs.countP (fun t ↦ decide (t.1 ∈ A) != decide (t.2 ∈ A)) := by
  classical
  let f (x : X) := decide (x ∈ A)
  let p (e : Sym2 X) := decide (∃ x y, e = s(x,y) ∧ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)))
  have he : DBTLPrep.cutEdges sharp A = (edges.filter p).toFinset := by
    rw [DBTLPrep.cutEdges,sharp_edges,List.toFinset_filter]
    ext e
    simp [p]
  have hnd : edges.Nodup := by decide
  rw [he,List.toFinset_card_of_nodup (hnd.filter p),edges,List.filter_map,List.length_map,
    ← List.countP_eq_length_filter]
  have eq : p ∘ pairEdge = fun t ↦ f t.1 != f t.2 := by
    funext ⟨x,y⟩
    simp only [Function.comp_apply,p,pairEdge,f]
    apply Bool.eq_iff_iff.mpr
    simp
    constructor
    · rintro ⟨a,b,h,h'⟩
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
    exact fun h ↦ ⟨x,y,Or.inl ⟨rfl,rfl⟩,by tauto⟩
  rw [eq]

private theorem sharp_cut [DecidableRel sharp.Adj] (A : Finset X) :
    8 ≤ (sharp.edgeFinset \ DBTLPrep.cutEdges sharp A).card := by
  let f (x : X) := decide (x ∈ A)
  have hnd : edges.Nodup := by decide
  have hc : (DBTLPrep.cutEdges sharp A).card ≤ 20 := by
    rw [count_cut]
    change (pairs.countP fun t ↦ f t.1 != f t.2) ≤ 20
    have hf : f = ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10] := by
      funext x
      fin_cases x <;> rfl
    conv_lhs => arg 1; rw [hf]
    exact sharp_bool _ _ _ _ _ _ _ _ _ _ _
  have hn : sharp.edgeFinset.card = 28 := by
    rw [sharp_edges,List.toFinset_card_of_nodup hnd]
    rfl
  have := card_sdiff_add_card_inter sharp.edgeFinset (DBTLPrep.cutEdges sharp A)
  have := card_le_card (inter_subset_right (s₁ := sharp.edgeFinset) (s₂ := DBTLPrep.cutEdges sharp A))
  omega

private theorem tight_cut [DecidableRel sharp.Adj] :
    ∃ A, (sharp.edgeFinset \ DBTLPrep.cutEdges sharp A).card = 8 := by
  let A : Finset X := {0,3,4,5}
  have hc : (DBTLPrep.cutEdges sharp A).card = 20 := by
    rw [count_cut]
    decide
  have hn : sharp.edgeFinset.card = 28 := by
    rw [sharp_edges,List.toFinset_card_of_nodup (by decide : edges.Nodup)]
    rfl
  have sub {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (B : Finset W) :
      DBTLPrep.cutEdges G B ⊆ G.edgeFinset := filter_subset _ _
  have hsub := sub sharp A
  exact ⟨A,by rw [card_sdiff_of_subset hsub,hn,hc]⟩

private theorem sharp_pack : ∃ P, sharp.IsTrianglePacking P ∧ P.card = 4 := by
  let P : Finset (Finset X) := {{0,3,6},{4,8,9},{5,8,10},{0,9,10}}
  refine ⟨P,⟨?_,?_⟩,by decide⟩
  · intro t ht
    simp only [P,mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      rw [is3Clique_triple_iff,sharp,fromEdgeSet_adj,fromEdgeSet_adj,fromEdgeSet_adj] <;> decide
  · intro a ha b hb
    simp only [mem_coe,P,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- Sharpness of the **strict** `2 * |S| - 1` bound at `k = 11` (not of DBTL itself, since DBTL
holds at `n = 11`): exhibits a dense `11`-vertex graph (`m = 28 > 55/2`) and a `4`-edge set `S`
with `G - S` `C_5`-colorable, a `4`-triangle packing, and `τ_bip(G) = 8 = 2 * |S|`. -/
theorem sharpness_eleven :
    ∃ (G : SimpleGraph (Fin 11)) (_inst : DecidableRel G.Adj) (S : Finset (Sym2 (Fin 11)))
      (c : Fin 11 → Fin 5), G.edgeFinset.card = 28 ∧ ↑S ⊆ G.edgeSet ∧ S.card = 4 ∧
        IsC5Coloring (G.deleteEdges ↑S) c ∧
        (∃ P, G.IsTrianglePacking P ∧ P.card = 4) ∧
        (∃ A, (G.edgeFinset \ DBTLPrep.cutEdges G A).card = 8) ∧
        ∀ A, 8 ≤ (G.edgeFinset \ DBTLPrep.cutEdges G A).card := by
  classical
  refine ⟨sharp,inferInstance,del,col,?_,?_,by decide,?_,sharp_pack,tight_cut,sharp_cut⟩
  · rw [sharp_edges,List.toFinset_card_of_nodup (by decide : edges.Nodup)]
    rfl
  · rw [← coe_edgeFinset,sharp_edges,coe_subset]
    decide
  intro u v h
  rw [deleteEdges_adj,sharp,fromEdgeSet_adj] at h
  exact (by decide +kernel : ∀ u v : X, (s(u,v) ∈ edges.toFinset ∧ u ≠ v) ∧ s(u,v) ∉ del →
    col v = col u+1 ∨ col u = col v+1) u v h
end Erdos167.C5HomExclusion
