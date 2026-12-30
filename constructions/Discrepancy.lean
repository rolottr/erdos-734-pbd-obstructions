import Spread

open Finset

namespace Design734
namespace Discrepancy

variable {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}

theorem pencil (hp : H.IsPairwiseBalancedDesign) {f : V → ℝ} (hf : ∑ x, f x = 0)
    (x : V) : (∑ e ∈ H with x ∈ e, ∑ y ∈ e, f y) =
      ((#{e ∈ H | x ∈ e} : ℝ)-1) * f x := by
  let A := H.filter (fun e => x ∈ e)
  have hc (y : V) : (∑ e ∈ A, if y ∈ e then f y else 0) =
      f y + if y = x then ((A.card : ℝ)-1)*f x else 0 := by
    by_cases hy : y = x
    · subst y
      rw [sum_congr rfl (g := fun _ => f x) (fun e he => ite_eq_left (mem_filter.mp he).2)]
      simp
      ring
    · obtain ⟨b,⟨hb,hx,hby⟩,hu⟩ := (pbd_iff H).mp hp |>.2 x y (Ne.symm hy)
      rw [ite_eq_right hy,add_zero,sum_eq_single_of_mem b (mem_filter.mpr ⟨hb,hx⟩),ite_eq_left hby]
      intro e he hne
      exact ite_eq_right fun hey => hne (hu e ⟨(mem_filter.mp he).1,(mem_filter.mp he).2,hey⟩)
  have he (e : Finset V) : ∑ y ∈ e, f y = ∑ y : V, if y ∈ e then f y else 0 := by
    rw [← sum_filter]
    simp
  change (∑ e ∈ A, ∑ y ∈ e, f y) = _
  simp_rw [he]
  rw [sum_comm]
  simp_rw [hc,sum_add_distrib,hf]
  simp [A]

theorem gram (hp : H.IsPairwiseBalancedDesign) {f : V → ℝ} (hf : ∑ x, f x = 0) :
    (∑ e ∈ H, (∑ x ∈ e, f x)^2) =
      ∑ x, ((#{e ∈ H | x ∈ e} : ℝ)-1)*(f x)^2 := by
  have he (e : Finset V) : (∑ x ∈ e, f x)^2 =
      ∑ x : V, if x ∈ e then f x * (∑ y ∈ e, f y) else 0 := by
    rw [← sum_filter,← sum_mul,sq]
    simp
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,← mul_sum,pencil hp hf]
  ring

theorem subset_energy (hp : H.IsPairwiseBalancedDesign)
    (W : Finset V) {p : ℝ} (h : (Fintype.card V : ℝ) * p = W.card)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑ e ∈ H, ((↑(e ∩ W).card : ℝ) - p * e.card)^2 ≤ ∑ e ∈ H, (e.card : ℝ) := by
  let f (x : V) := (if x ∈ W then (1:ℝ) else 0)-p
  have he (e : Finset V) : ∑ x ∈ e, f x = (↑(e ∩ W).card : ℝ) - p * e.card := by
    simp [f,sum_sub_distrib,mul_comm]
  have hf : ∑ x, f x = 0 := by
    rw [he,mul_comm]
    simp [h]
  have hd : (∑ e ∈ H, (e.card : ℝ)) = ∑ x : V, (#{e ∈ H | x ∈ e} : ℝ) := by
    have hu (e : Finset V) : (e.card : ℝ) = ∑ x : V, if x ∈ e then (1:ℝ) else 0 := by
      rw [← sum_filter]
      simp
    simp_rw [hu]
    rw [sum_comm]
    simp
  simp_rw [← he]
  rw [gram hp hf,hd]
  apply sum_le_sum
  intro x _
  have hx : f x ^ 2 ≤ 1 := by
    unfold f
    split <;> nlinarith
  nlinarith only [sq_nonneg (f x),mul_le_mul_of_nonneg_left hx
    (Nat.cast_nonneg (α := ℝ) #{e ∈ H | x ∈ e})]

theorem spike_transfer (hp : H.IsPairwiseBalancedDesign)
    (W : Finset V) {p : ℝ} (h : (Fintype.card V : ℝ) * p = W.card)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {U : Finset (Finset V)} (hu : U ⊆ H)
    {μ d : ℝ} {w M : ℕ} (ht : ∀ e ∈ U, |((e ∩ W).card : ℝ) - μ| ≤ d)
    (hd : d ≤ p*w) (hm : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M) :
    ((U.card : ℝ) - (2*(w:ℝ)+1)*M) * (p*w-d)^2 ≤ ∑ e ∈ H, (e.card : ℝ) := by
  classical
  let S := U.filter fun e => |(e.card : ℝ) - μ/p| ≤ w
  have hs : S ⊆ U := filter_subset _ _
  have small := window_bound (hs.trans hu) (μ := μ/p) (w := w)
    (fun e he => (mem_filter.mp he).2) hm
  have hc : (U.card : ℝ) - (2*(w:ℝ)+1)*M ≤ (↑(U \ S).card : ℝ) := by
    have hh : (S.card : ℝ) ≤ (2*(w:ℝ)+1)*M := by exact_mod_cast small
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    linarith
  calc
    _ ≤ (↑(U \ S).card : ℝ) * (p*w-d)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = ∑ _ ∈ U \ S, (p*w-d)^2 := by simp
    _ ≤ ∑ e ∈ U \ S, ((↑(e ∩ W).card : ℝ) - p * e.card)^2 := by
      apply sum_le_sum
      intro e he
      obtain ⟨he,hne⟩ := mem_sdiff.mp he
      have hb : (w:ℝ) < |(e.card:ℝ)-μ/p| := lt_of_not_ge
        (fun h => hne (mem_filter.mpr ⟨he,h⟩))
      have hc := mul_lt_mul_of_pos_left hb hp₀
      have heq : p * |(e.card:ℝ)-μ/p| = |p * e.card-μ| := by
        have hv := abs_mul p ((e.card:ℝ)-μ/p)
        rw [abs_of_pos hp₀,mul_sub,mul_div_cancel₀ _ hp₀.ne'] at hv
        exact hv.symm
      rw [heq] at hc
      have hd' := abs_le.mp (ht e he)
      have hl : p*w-d ≤ |((e ∩ W).card : ℝ) - p*e.card| := by
        rcases lt_abs.mp hc with hh|hh
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      simpa only [sq_abs] using pow_le_pow_left₀ (sub_nonneg.mpr hd) hl 2
    _ ≤ ∑ e ∈ H, ((↑(e ∩ W).card : ℝ) - p * e.card)^2 :=
      sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hu) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := subset_energy hp W h hp₀.le hp₁

end Discrepancy

end Design734
