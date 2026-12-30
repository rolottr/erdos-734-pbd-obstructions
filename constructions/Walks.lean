import Mathlib

open Finset
open scoped Pointwise

namespace Design734
namespace Walks

variable {F : Type} [DecidableEq F] (A B : Finset F) (E : F → F → Prop) [DecidableRel E]

def nb (a : F) := B.filter (E a)
def joint (x y : F) := {a ∈ A | E a x ∧ E a y}

def bad (T : Finset F) (l : ℕ) :=
  {p ∈ T ×ˢ T | (joint A E p.1 p.2).card < l}

def edges := ∑ a ∈ A, (nb B E a).card

omit [DecidableEq F] in
theorem total_bad (l : ℕ) :
    (∑ a ∈ A, (bad A E (nb B E a) l).card) ≤ B.card^2*l := by
  let f (a : F) (p : F × F) :=
    if (joint A E p.1 p.2).card < l ∧ E a p.1 ∧ E a p.2 then 1 else 0
  have he (a : F) : (bad A E (nb B E a) l).card = ∑ p ∈ B ×ˢ B, f a p := by
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext p
    simp only [bad,nb,mem_filter,mem_product]
    tauto
  have hl (p : F × F) : (∑ a ∈ A, f a p) ≤ l := by
    by_cases h : (joint A E p.1 p.2).card < l
    · simp only [f,h,true_and,← sum_filter,sum_const,smul_eq_mul,mul_one]
      exact h.le
    · simp [f,h]
  simp_rw [he]
  rw [sum_comm]
  exact (sum_le_sum (fun p _ => hl p)).trans (by simp [sq])

omit [DecidableEq F] in
theorem select (l : ℕ)
    (hd : A.card * (4*l)^2 + 8*(B.card^2*l) ≤ (edges A B E)^2 / A.card)
    (ha : A.Nonempty) :
    ∃ T ⊆ B, 4*l ≤ T.card ∧ 8*(bad A E T l).card ≤ T.card^2 := by
  have hc : (edges A B E)^2 / A.card ≤ ∑ a ∈ A, (nb B E a).card^2 := by
    rw [Nat.div_le_iff_le_mul_add_pred ha.card_pos]
    have hs : (∑ a ∈ A, (nb B E a).card)^2 ≤ A.card * ∑ a ∈ A, (nb B E a).card^2 := sq_sum_le_card_mul_sum_sq ..
    unfold edges
    omega
  by_contra! h
  have he : (∑ a ∈ A, (nb B E a).card^2) <
      ∑ a ∈ A, ((4*l)^2+8*(bad A E (nb B E a) l).card) := by
    apply sum_lt_sum_of_nonempty ha
    intro a _
    rcases lt_or_ge (nb B E a).card (4*l) with hs|hs
    · have hsq := Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)
      omega
    · have hb := h (nb B E a) (filter_subset _ _) hs
      omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at he
  have hh := total_bad A B E l
  omega

def paths (x y : F) :=
  B.biUnion fun v => ({v} : Finset F) ×ˢ (joint A E x v ×ˢ joint A E y v)

theorem path_count (x y : F) :
    (paths A B E x y).card = ∑ v ∈ B, (joint A E x v).card*(joint A E y v).card := by
  unfold paths
  rw [card_biUnion]
  · simp
  intro i _ j _ hij
  rw [Function.onFun,disjoint_left]
  intro p hi hj
  exact hij ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
    (mem_singleton.mp (mem_product.mp hj).1))

def poor (T : Finset F) (l : ℕ) (x : F) :=
  {v ∈ T | (joint A E x v).card < l}

theorem prune {l : ℕ} (hl : 0 < l) {T : Finset F} (ht : T ⊆ B)
    (hc : 4*l ≤ T.card) (hb : 8*(bad A E T l).card ≤ T.card^2) :
    ∃ U ⊆ B, l ≤ U.card ∧ ∀ x ∈ U, ∀ y ∈ U, l^3 ≤ (paths A B E x y).card := by
  let U := T.filter fun x => 4*(poor A E T l x).card ≤ T.card
  have hu : U ⊆ T := filter_subset _ _
  have hs : ∑ x ∈ T, (poor A E T l x).card = (bad A E T l).card := by
    have hh (x : F) : (poor A E T l x).card =
        ∑ y ∈ T, if (joint A E x y).card < l then 1 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      rfl
    simp_rw [hh]
    rw [← sum_product',← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  have hsmall : (T \ U).card*T.card ≤ 4*(bad A E T l).card := by
    rw [← hs,mul_sum]
    calc
      _ = ∑ _ ∈ T \ U, T.card := by simp
      _ ≤ ∑ x ∈ T \ U, 4*(poor A E T l x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hx,h⟩))
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have hsize : l ≤ U.card := by
    have ht' : 0 < T.card := by omega
    have hh : 2*(T \ U).card ≤ T.card := by
      apply Nat.le_of_mul_le_mul_right _ ht'
      nlinarith
    rw [card_sdiff_of_subset hu] at hh
    omega
  refine ⟨U,hu.trans ht,hsize,?_⟩
  intro x hx y hy
  let S := T \ (poor A E T l x ∪ poor A E T l y)
  have hc' : l ≤ S.card := by
    have hh := card_union_le (poor A E T l x) (poor A E T l y)
    have hh' := le_card_sdiff (t := T) (s := poor A E T l x ∪ poor A E T l y)
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    unfold S
    omega
  rw [path_count]
  calc
    _ ≤ ∑ _ ∈ S, l*l := by
      rw [sum_const,smul_eq_mul]
      exact le_trans (by apply le_of_eq; ring) (Nat.mul_le_mul_right (l*l) hc')
    _ ≤ ∑ v ∈ S, (joint A E x v).card*(joint A E y v).card := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      exact Nat.mul_le_mul (le_of_not_gt (fun h => hn (mem_union_left _
        (mem_filter.mpr ⟨hv,h⟩)))) (le_of_not_gt (fun h => hn (mem_union_right _
          (mem_filter.mpr ⟨hv,h⟩))))
    _ ≤ _ := sum_le_sum_of_subset (sdiff_subset.trans ht)



variable [Field F]

def projection (t : F) :=
  (A.biUnion fun a => (nb B E a).image fun b => a+t*b)

theorem mem_projection {x y : F} (t : F) (hx : x ∈ A) (hy : y ∈ B) (he : E x y) :
    x+t*y ∈ projection A B E t :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩,rfl⟩⟩

def labels (t : F) :=
  let Z := projection A B E 1
  Z ×ˢ (Z ×ˢ (Z ×ˢ projection A B E t))

def decode (p : F × F × F × F) := p.1-p.2.1+p.2.2.1-p.2.2.2

def encode (x y t : F) (v : F × F × F) :=
  (v.2.1+x,v.2.1+v.1,v.2.2+v.1,v.2.2+t*y)

omit [DecidableEq F] in
theorem injective (x y t : F) : Function.Injective (encode x y t) := by
  rintro ⟨v,a,b⟩ ⟨w,c,d⟩ h
  simp only [encode,Prod.mk.injEq,add_left_inj] at h
  obtain ⟨rfl,h,_,rfl⟩ := h
  simp_all

theorem fiber_size {x y : F} (hx : x ∈ B) (hy : y ∈ B) (t : F) :
    (paths A B E x y).card ≤ #{p ∈ labels A B E t | decode p = x-t*y} := by
  apply card_le_card_of_injOn (encode x y t) _ (injective x y t).injOn
  rintro ⟨v,a,b⟩ hp
  obtain ⟨w,hw,hp⟩ := mem_biUnion.mp hp
  obtain ⟨he,hp⟩ := mem_product.mp hp
  obtain rfl : v=w := mem_singleton.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨ha,hax,hav⟩ := mem_filter.mp ha
  obtain ⟨hb,hby,hbv⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨?_,by simp only [decode,encode]; ring⟩
  refine mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩⟩
  · simpa [encode] using mem_projection A B E 1 ha hx hax
  · simpa [encode] using mem_projection A B E 1 ha hw hav
  · simpa [encode] using mem_projection A B E 1 hb hw hbv
  · exact mem_projection A B E t hb hy hby

theorem project_small {U : Finset F} (hu : U ⊆ B) {l : ℕ}
    (hc : ∀ x ∈ U, ∀ y ∈ U, l^3 ≤ (paths A B E x y).card) (t : F) :
    (U - U.image (fun z => t*z)).card * l^3 ≤
      (projection A B E 1).card^3 * (projection A B E t).card := by
  let V := U - U.image (fun z => t*z)
  let L := labels A B E t
  have h (z : F) (hz : z ∈ V) : l^3 ≤ #{p ∈ L | decode p = z} := by
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_sub.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact (hc x hx y hy).trans (fiber_size A B E (hu hx) (hu hy) t)
  have hd : Set.PairwiseDisjoint (↑V) (fun z => L.filter fun p => decode p = z) := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro p hi hj
    exact hij (((mem_filter.mp hi).2).symm.trans (mem_filter.mp hj).2)
  have he := sum_le_sum h
  rw [← card_biUnion hd] at he
  rw [sum_const,smul_eq_mul] at he
  have hsub : V.biUnion (fun z => L.filter fun p => decode p = z) ⊆ L := by
    intro p hp
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hz).1
  refine he.trans ((card_le_card hsub).trans (le_of_eq ?_))
  simp only [L,labels,card_product]
  ring

theorem simultaneous (l : ℕ) (hl : 0 < l)
    (hd : A.card * (4*l)^2 + 8*(B.card^2*l) ≤ (edges A B E)^2 / A.card)
    (ha : A.Nonempty) :
    ∃ U ⊆ B, l ≤ U.card ∧ ∀ t : F, (U - U.image (fun z => t*z)).card * l^3 ≤
      (projection A B E 1).card^3 * (projection A B E t).card := by
  obtain ⟨T,ht,hc,hb⟩ := select A B E l hd ha
  obtain ⟨U,hu,hl',hw⟩ := prune A B E hl ht hc hb
  exact ⟨U,hu,hl',project_small A B E hu hw⟩

end Walks


end Design734
