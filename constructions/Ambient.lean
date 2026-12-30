import Spread
import Layers

open Finset

namespace Design734
namespace Ambient

variable {X I : Type} [Fintype X] [DecidableEq X] (A : Finset I) (B : I → Finset X)

def blocks := (A.image B).filter fun e => 2 ≤ e.card

theorem flag_total {r : ℕ} (hdeg : ∀ x : X, #{i ∈ A | x ∈ B i} = r) :
    (∑ i ∈ A, (B i).card) = Fintype.card X * r := by
  have ht (i : I) : (B i).card = ∑ x, if x ∈ B i then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [ht]
  rw [sum_comm]
  simp_rw [← sum_filter,sum_const,smul_eq_mul,mul_one,hdeg]
  simp

theorem pair_total (hpair : ∀ x y : X, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1) :
    (∑ i ∈ A, (B i).card*((B i).card-1)) ≤ Fintype.card X * (Fintype.card X-1) := by
  have ht (x y : X) (hxy : x ≠ y) : (∑ i ∈ A, Layers.pair (B i) x y) ≤ 1 := by
    simpa [Layers.pair,← sum_filter] using hpair x y hxy
  simp_rw [← Layers.pair_sum]
  rw [sum_comm]
  trans (∑ _x : X, (Fintype.card X-1))
  · apply sum_le_sum
    intro x _
    rw [sum_comm]
    exact (sum_le_sum (fun y hy => ht x y (mem_erase.mp hy).1.symm)).trans
      (by simp [card_erase_of_mem])
  · simp

omit [Fintype X] in
theorem active_inj (hpair : ∀ x y : X, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    {U : Finset I} (hu : U ⊆ A) (hs : ∀ i ∈ U, 2 ≤ (B i).card) :
    Set.InjOn B (↑U) := by
  intro i hi j hj he
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hs i hi)
  exact card_le_one.mp (hpair x y hxy) i (mem_filter.mpr ⟨hu hi,hx,hy⟩) j
    (mem_filter.mpr ⟨hu hj,he ▸ hx,he ▸ hy⟩)

omit [Fintype X] in
theorem active_window (hpair : ∀ x y : X, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    {M w : ℕ} (hm : ∀ t : ℕ, #{e ∈ blocks A B | e.card = t} ≤ M)
    {U : Finset I} (hu : U ⊆ A) (hs : ∀ i ∈ U, 2 ≤ (B i).card)
    (μ : ℝ) (hw : ∀ i ∈ U, |((B i).card:ℝ)-μ| ≤ w) :
    U.card ≤ (2*w+1)*M := by
  have hf : U.image B ⊆ blocks A B := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_image_of_mem B (hu hi),hs i hi⟩
  rw [← card_image_of_injOn (active_inj A B hpair hu hs)]
  apply window_bound hf _ hm (μ := μ)
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact hw i hi

theorem near_linear {r M w : ℕ} (hdeg : ∀ x : X, #{i ∈ A | x ∈ B i} = r)
    (hpair : ∀ x y : X, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    (ha : A.card ≤ r*r) (hm : ∀ t : ℕ, #{e ∈ blocks A B | e.card = t} ≤ M) :
    Fintype.card X * r * w ≤
      r*r*w + w^2*((2*w+1)*M) + Fintype.card X * (Fintype.card X-1) := by
  classical
  let U := A.filter (fun i => 2 ≤ (B i).card ∧ (B i).card ≤ w)
  have hc : U.card ≤ (2*w+1)*M := by
    refine active_window A B hpair hm (filter_subset _ _)
      (fun i hi => (mem_filter.mp hi).2.1) 0 ?_
    intro i hi
    rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (mem_filter.mp hi).2.2
  have hh (i : I) (hi : i ∈ A) :
      (B i).card * w ≤ w + (if i ∈ U then w^2 else 0) + (B i).card*((B i).card-1) := by
    split
    next hi' => nlinarith [(mem_filter.mp hi').2.2]
    next hn =>
      by_cases ht : 2 ≤ (B i).card
      · have : w < (B i).card := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hi,ht,h⟩))
        nlinarith [Nat.mul_le_mul_left (B i).card (show w ≤ (B i).card-1 by omega)]
      · nlinarith [Nat.mul_le_mul_right w (show (B i).card ≤ 1 by omega)]
  have he := sum_le_sum hh
  have hu : U ⊆ A := filter_subset _ _
  rw [← sum_mul,flag_total A B hdeg,sum_add_distrib,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hu,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at he
  nlinarith only [he,Nat.mul_le_mul_right w ha,Nat.mul_le_mul_left (w^2) hc,pair_total A B hpair]


theorem low_degree {r M w : ℕ} (hr : 0 < r) (hrn : 2*r ≤ Fintype.card X)
    (hdeg : ∀ x : X, #{i ∈ A | x ∈ B i} = r)
    (hpair : ∀ x y : X, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    (ha : A.card ≤ r*r) (hm : ∀ t : ℕ, #{e ∈ blocks A B | e.card = t} ≤ M)
    (hw : 16*Fintype.card X ≤ w^2*r) : r^2 ≤ 8*((2*w+1)*M) := by
  classical
  let μ : ℝ := Fintype.card X / (r:ℝ)
  let U := A.filter (fun i => 2 ≤ (B i).card ∧ |((B i).card:ℝ)-μ| ≤ w)
  have hc : U.card ≤ (2*w+1)*M := active_window A B hpair hm (filter_subset _ _)
    (fun _ hi => (mem_filter.mp hi).2.1) μ (fun _ hi => (mem_filter.mp hi).2.2)
  have hpr : (0:ℝ) < r := by positivity
  have he : μ*r = Fintype.card X := div_mul_cancel₀ _ hpr.ne'
  have hμ : 2 ≤ μ := (le_div_iff₀ hpr).mpr (by exact_mod_cast hrn)
  have hw' : 16 * μ ≤ (w:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ hpr
    rw [mul_assoc,he]
    exact_mod_cast hw
  have hh (i : I) (hi : i ∈ A) :
      4*((B i).card : ℝ) ≤ 4 + (if i ∈ U then 8*μ else 0) + (((B i).card:ℝ)-μ)^2 := by
    have hg : 4*((B i).card:ℝ) ≤ 8*μ + (((B i).card:ℝ)-μ)^2/2 := by
      nlinarith [sq_nonneg (((B i).card:ℝ)-μ-4)]
    split
    · nlinarith [sq_nonneg (((B i).card:ℝ)-μ)]
    next hn =>
      by_cases ht : 2 ≤ (B i).card
      · have hv : (w:ℝ) < |((B i).card:ℝ)-μ| :=
          lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hi,ht,h⟩))
        have hs := pow_le_pow_left₀ (Nat.cast_nonneg w) hv.le 2
        rw [sq_abs] at hs
        linarith
      · have ht' : ((B i).card:ℝ) ≤ 1 := by exact_mod_cast (show (B i).card ≤ 1 by omega)
        nlinarith [sq_nonneg (((B i).card:ℝ)-μ)]
  have hs := sum_le_sum hh
  have hu : U ⊆ A := filter_subset _ _
  rw [← mul_sum,← Nat.cast_sum,flag_total A B hdeg,Nat.cast_mul,sum_add_distrib,
    sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hv : (∑ i ∈ A, (((B i).card:ℝ)-μ)^2) ≤ (Fintype.card X:ℝ)*r :=
    variance_indexed A B hr hdeg hpair ha
  have ha' : (A.card : ℝ) ≤ (r:ℝ)*r := by exact_mod_cast ha
  have hr' : 2*(r:ℝ) ≤ Fintype.card X := by exact_mod_cast hrn
  have hu' : (r:ℝ)^2 ≤ 8*U.card := by
    apply le_of_mul_le_mul_left _ (show 0 < μ by linarith)
    nlinarith only [hs,hv,ha',mul_le_mul_of_nonneg_right hr' hpr.le,
      congrArg (fun z : ℝ => z*r) he]
  exact le_trans (by exact_mod_cast hu') (Nat.mul_le_mul_left _ hc)
end Ambient

end Design734
