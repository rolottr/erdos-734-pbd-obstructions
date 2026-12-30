import Mathlib

open Finset

namespace Design734
namespace Counts

variable {I L : Type} [Fintype I] [Fintype L] [DecidableEq L]

def excess (p : ℕ) (u : I → L) (k : I → ℕ) (x : L) :=
  ∑ i, if u i = x then k i*(p-k i) else 0

def pencil (p : ℕ) (u : I → L) (k : I → ℕ) (x : L) :=
  ∑ i, if u i = x then (p-1)*k i else k i*(k i-1)

omit [Fintype L] in
theorem split {p : ℕ} (u : I → L) (k : I → ℕ)
    (hk : ∀ i, 0 < k i ∧ k i ≤ p) (x : L) :
    pencil p u k x + ∑ i, k i = excess p u k x + ∑ i, k i^2 := by
  unfold pencil excess
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  obtain ⟨hl,hh⟩ := hk i
  split
  · have hs : p = p-1+1 := by omega
    have hu : p-k i+k i=p := by omega
    nlinarith only [congrArg (fun z => z*k i) hs,congrArg (fun z => z*k i) hu]
  · have hs : k i = k i-1+1 := by omega
    nlinarith only [congrArg (fun z => z*k i) hs]

theorem total {p : ℕ} (u : I → L) (k : I → ℕ) (hk : ∀ i, 0 < k i ∧ k i ≤ p) :
    (∑ x, excess p u k x) + (∑ i, k i^2) = p * ∑ i, k i := by
  unfold excess
  rw [sum_comm,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp
  have hh : p-k i+k i=p := Nat.sub_add_cancel (hk i).2
  nlinarith only [congrArg (fun z => z*k i) hh]

theorem moments {p t : ℕ} (hp : 2 ≤ p) (hL : Fintype.card L = p+1)
    (u : I → L) (k : I → ℕ) (hk : ∀ i, 0 < k i ∧ k i ≤ p)
    (hh : ∀ x, pencil p u k x = p^2*(p-1))
    (he : ∀ x, excess p u k x = t*p*(p-1)) :
    (∑ i, k i) = (t+1)*p^2 ∧ (∑ i, k i^2) = p^3+t*p ∧
      (t+1)^2*p^3 ≤ Fintype.card I*(p^2+t) := by
  obtain ⟨x⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  have hs := split u k hk x
  rw [hh,he] at hs
  have ht := total u k hk
  simp_rw [he,sum_const,card_univ,hL,smul_eq_mul] at ht
  have hz : p-1+1=p := by omega
  have h₁ : (∑ i, k i) = (t+1)*p^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by omega)
    rw [show (p-1)*(∑ i, k i) = p*(∑ i, k i) - ∑ i, k i by
      exact Nat.sub_one_mul _ _]
    rw [← ht]
    apply Nat.sub_eq_of_eq_add
    nlinarith only [hs]
  have h₂ : (∑ i, k i^2) = p^3+t*p := by
    rw [h₁] at hs
    nlinarith only [hs,congrArg (fun z => z * (p^2:ℕ)) hz,
      congrArg (fun z => z*t*p) hz]
  refine ⟨h₁,h₂,?_⟩
  have hc : (∑ i, k i)^2 ≤ (univ : Finset I).card * ∑ i, k i^2 := sq_sum_le_card_mul_sum_sq ..
  rw [h₁,h₂,card_univ] at hc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  nlinarith only [hc]

omit [Fintype L] in
theorem collision {p : ℕ} (hprime : p.Prime) (u : I → L) (k : I → ℕ)
    (hk : ∀ i, 0 < k i)
    (hmod : ∀ v, p ∣ ∑ i, if u i = v then k i^2 else 0)
    (hcap : ∀ v, (∑ i, if u i = v then k i else 0) ≤ p)
    (i : I) (hi : k i < p) :
    ∃ j, j ≠ i ∧ u j = u i ∧ k j < p := by
  classical
  by_contra! h
  have hh (j : I) (hne : j ≠ i) : u j ≠ u i := by
    intro he
    have hu := h j hne he
    have hl := sum_le_sum_of_subset (show ({i,j} : Finset I) ⊆ univ from subset_univ _)
      (f := fun a => if u a = u i then k a else 0)
    rw [sum_pair hne.symm,ite_eq_left rfl,ite_eq_left he] at hl
    have := hcap (u i)
    have := hk i
    omega
  have hd := hmod (u i)
  rw [sum_eq_single_of_mem i (mem_univ i),ite_eq_left rfl] at hd
  · exact hi.not_ge (Nat.le_of_dvd (hk i) (hprime.dvd_of_dvd_pow hd))
  · intro j _ hne
    exact ite_eq_right (hh j hne)

end Counts


end Design734
