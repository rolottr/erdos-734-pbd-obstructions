import Mathlib

open Finset

namespace Design734
namespace Corners

variable {X G : Type} [DecidableEq X] [DecidableEq G] [Fintype G] [AddCommGroup G]
    (A : Finset X) (P : Finset G) (D : X → Finset G) (d : X → X → G → G)

def Covers := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ z : G,
  #{c ∈ P | z+d x y c ∈ D x ∩ D y} = 1

omit [Fintype G] [DecidableEq X] in
theorem hit_eq (h : Covers A P D d) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (z : G) : (∑ c ∈ P, if z+d x y c ∈ D x ∩ D y then 1 else 0) = 1 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,h x hx y hy hne z]

omit [DecidableEq X] in
theorem overlap (h : Covers A P D d) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    P.card * (D x ∩ D y).card = Fintype.card G := by
  have hh (c : G) : (∑ z : G, if z+d x y c ∈ D x ∩ D y then 1 else 0) =
      (D x ∩ D y).card := by
    refine Eq.trans (Equiv.sum_comp (Equiv.addRight (d x y c)) (fun z => if z ∈ D x ∩ D y then (1:ℕ) else 0)) ?_
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext z
    simp
  have he := sum_congr (s₁ := (univ : Finset G)) rfl (fun z _ => hit_eq A P D d h hx hy hne z)
  rw [sum_comm] at he
  simpa only [hh,sum_const,smul_eq_mul,card_univ,mul_one] using he

def missing (x : X) := univ \ D x

def fill (c : G) := ∑ x ∈ A, ∑ y ∈ A.erase x,
  ∑ z ∈ missing D x, if z+d x y c ∈ D x ∩ D y then 1 else 0

def target := ∑ x ∈ A, ∑ y ∈ A.erase x,
  (missing D x).card * (D x ∩ D y).card

theorem all_fill (h : Covers A P D d) (hd : ∀ x y, d x y 0 = 0) :
    (∑ c ∈ P.erase 0, fill A D d c) = (A.card-1)*∑ x ∈ A, (missing D x).card := by
  unfold fill
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  have hh (y : X) (hy : y ∈ A.erase x) (z : G) (hz : z ∈ missing D x) :
      (∑ c ∈ P.erase 0, if z+d x y c ∈ D x ∩ D y then 1 else 0) = 1 := by
    refine Eq.trans ?_ (hit_eq A P D d h hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm z)
    apply sum_subset (erase_subset _ _)
    intro c hc hn
    have h₀ : c = 0 := by_contradiction fun hne => hn (mem_erase.mpr ⟨hne,hc⟩)
    rw [h₀,hd,add_zero]
    exact ite_eq_right (fun he => (mem_sdiff.mp hz).2 (mem_inter.mp he).1)
  trans ∑ _ ∈ A.erase x, (missing D x).card
  · apply sum_congr rfl
    intro y hy
    rw [sum_comm]
    simpa using sum_congr (s₁ := missing D x) rfl (hh y hy)
  · simp [card_erase_of_mem hx]

theorem target_eq (h : Covers A P D d) :
    P.card * target A D =
    Fintype.card G*((A.card-1)*∑ x ∈ A, (missing D x).card) := by
  unfold target
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  trans ∑ _ ∈ A.erase x, (missing D x).card * Fintype.card G
  · apply sum_congr rfl
    intro y hy
    rw [mul_left_comm,overlap A P D d h hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm]
  · rw [sum_const,smul_eq_mul,card_erase_of_mem hx]
    ring

theorem many_missing (h : Covers A P D d) (hk : 2 ≤ P.card) (hm : 2 ≤ A.card) :
    A.card * Fintype.card G ≤ 4 * ∑ x ∈ A, (missing D x).card := by
  let g (x : X) := (missing D x).card
  have hh (x) (hx : x ∈ A) (y) (hy : y ∈ A.erase x) :
      Fintype.card G ≤ 2*(g x + g y) := by
    have hu : (univ : Finset G) ⊆ (D x ∩ D y) ∪ (missing D x ∪ missing D y) := by
      intro z _
      simp [missing]
      tauto
    have he := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_univ] at he
    have hs := Nat.mul_le_mul_right (D x ∩ D y).card hk
    rw [overlap A P D d h hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm] at hs
    unfold g
    omega
  have hs (x) (hx : x ∈ A) :
      (∑ _y ∈ A.erase x, Fintype.card G) + 2*g x ≤
      2*((A.card-1)*g x + ∑ y ∈ A, g y) := by
    have ht := sum_le_sum (hh x hx)
    rw [← mul_sum,sum_add_distrib,sum_const (s := A.erase x) (b := g x),
      smul_eq_mul,card_erase_of_mem hx] at ht
    have hu := sum_erase_add _ g hx
    omega
  have hs' (x) (hx : x ∈ A) :
      (A.card-1)*Fintype.card G + 2*g x ≤ 2*((A.card-1)*g x + ∑ y ∈ A, g y) := by
    simpa [card_erase_of_mem hx] using hs x hx
  have ht := sum_le_sum hs'
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,
    sum_const,smul_eq_mul] at ht
  change A.card * Fintype.card G ≤ 4*∑ x ∈ A, g x
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card-1 by omega)
  nlinarith only [ht,congrArg (fun z => z * ∑ x ∈ A, g x)
    (show A.card = A.card-1+1 by omega)]

theorem obstruction (h : Covers A P D d) (hk : 2 ≤ P.card) (hm : 2 ≤ A.card)
    (hp : 0 ∈ P) (hd : ∀ x y, d x y 0 = 0) {E : ℕ}
    (hcost : ∀ c ∈ P.erase 0, Fintype.card G * fill A D d c ≤ target A D + E) :
    A.card * (A.card-1) * (Fintype.card G)^2 ≤ 4*P.card*(P.card-1)*E := by
  have he := sum_le_sum hcost
  rw [← mul_sum,all_fill A P D d h hd,← target_eq A P D d h,
    sum_const,smul_eq_mul,card_erase_of_mem hp] at he
  have ht : target A D ≤ (P.card-1)*E := by
    nlinarith only [he,congrArg (fun z => z * target A D)
      (show P.card = P.card-1+1 by omega)]
  have hs := Nat.mul_le_mul_left P.card ht
  rw [target_eq A P D d h] at hs
  have hl := Nat.mul_le_mul_left (Fintype.card G*(A.card-1)) (many_missing A P D d h hk hm)
  nlinarith only [hs,hl]

end Corners



end Design734
