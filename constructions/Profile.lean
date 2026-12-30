import Colors

open Finset
open scoped BigOperators
open Design734.Mixing

namespace Design734
namespace Colors

variable {X L I : Type} [Fintype X] [Nonempty X] [Fintype L] [DecidableEq L]

def len (c : X → L) (i : L) := #{x | c x = i}

noncomputable def prop (c : X → L) (i : L) := (len c i : ℝ) / Fintype.card X

omit [Fintype L] in
theorem prop_nn (c : X → L) (i : L) : 0 ≤ prop c i := by
  unfold prop; positivity

omit [Fintype L] [Nonempty X] in
theorem size_prop (A : I → X → L) (x : X) (a : I) :
    size A x a = prop (A a) (A a x) := by
  rw [size,Fintype.expect_eq_sum_div_card]
  simp [agree,prop,len, @eq_comm L (A a x)]

omit [Nonempty X] in
theorem prop_weight (c : X → L) (f : L → ℝ) :
    (∑ i, prop c i * f i) = 𝔼 x, f (c x) := by
  have he (i) : prop c i * f i = (∑ x ∈ univ.filter (fun x => c x=i), f i) /
      Fintype.card X := by
    simp [prop,len,div_mul_eq_mul_div]
  simp_rw [he]
  rw [← sum_div, sum_fiberwise' univ c f,Fintype.expect_eq_sum_div_card]

theorem prop_sum (c : X → L) : (∑ i, prop c i) = 1 := by
  simpa using prop_weight c (fun _ => 1)

noncomputable def mean (A : I → X → L) (a : I) := 𝔼 x, size A x a

noncomputable def dev (A : I → X → L) (a : I) := 𝔼 x, |fluct A x a|

omit [Nonempty X] in
theorem dev_sum (A : I → X → L) (a : I) :
    (∑ i, prop (A a) i * |prop (A a) i - mean A a|) = dev A a := by
  rw [prop_weight (A a) (fun i => |prop (A a) i - mean A a|)]
  simp_rw [← size_prop,dev,fluct,mean]

theorem discretize (A : I → X → L) (a : I) (hm : 8 ≤ Fintype.card X)
    (h : 1/4 ≤ mean A a) :
    ∃ i : L, 2 ≤ len (A a) i ∧ ∃ j ∈ Icc (1 : ℕ) 8,
      |(j : ℝ) * len (A a) i - Fintype.card X| ≤ 72 * dev A a * Fintype.card X := by
  classical
  let p := prop (A a)
  let μ := mean A a
  let U := univ.filter (fun i => 1/8 ≤ p i)
  have he : (∑ i, p i) = 1 := prop_sum _
  have hn : ∀ i, 0 ≤ p i := prop_nn _
  have hc : (U.card : ℝ) ≤ 8 := by
    have hh := sum_le_sum (s := U) (fun i hi => (mem_filter.mp hi).2)
    have h₁ := hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => hn i)).trans he.le)
    rw [sum_const,nsmul_eq_mul] at h₁
    linarith
  have hμ : 1/4 ≤ μ := h
  have hh (i : L) : |(if i ∈ U then μ else 0)-p i| ≤ 8 * (p i*|p i-μ|) := by
    split
    next hi =>
      have hi' : 1/8 ≤ p i := (mem_filter.mp hi).2
      rw [abs_sub_comm]
      nlinarith [abs_nonneg (p i-μ)]
    next hi =>
      have hi' : p i < 1/8 := lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
      rw [zero_sub,abs_neg,abs_of_nonneg (hn i)]
      nlinarith [neg_le_abs (p i-μ),hn i]
  have hdev : (∑ i, p i*|p i-μ|) = dev A a := dev_sum _ _
  have hclose : |(U.card : ℝ) * μ - 1| ≤ 8 * dev A a := by
    have hh' := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => hh i))
    rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,he,← mul_sum,hdev] at hh'
    exact hh'
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => size A x a) univ_nonempty
  have hi : μ ≤ p (A a x) := by
    change mean A a ≤ prop (A a) (A a x)
    rw [← size_prop]
    exact expect_le univ_nonempty hx
  let i := A a x
  have hiU : i ∈ U := mem_filter.mpr ⟨mem_univ _,by dsimp [i]; linarith⟩
  have hd : p i*|p i-μ| ≤ dev A a := by
    rw [← hdev]
    exact single_le_sum (f := fun i => p i*|p i-μ|)
      (fun j _ => mul_nonneg (hn j) (abs_nonneg _)) (mem_univ i)
  have hp : 1/8 ≤ p i := (mem_filter.mp hiU).2
  have ht : |(U.card : ℝ)*p i-1| ≤ 72 * dev A a := by
    have hh' := abs_add_le ((U.card : ℝ)*(p i-μ)) ((U.card : ℝ)*μ-1)
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ U.card by positivity),
      show (U.card : ℝ)*(p i-μ)+((U.card : ℝ)*μ-1) = (U.card : ℝ)*p i-1 by ring] at hh'
    have h' : |p i-μ| ≤ 8 * dev A a := by nlinarith [abs_nonneg (p i-μ)]
    nlinarith [abs_nonneg (p i-μ)]
  have hx' : (0 : ℝ) < Fintype.card X := by positivity
  have hv : p i * Fintype.card X = (len (A a) i : ℝ) := div_mul_cancel₀ _ hx'.ne'
  have hu : 1/4 ≤ p i := hμ.trans hi
  refine ⟨i,?_,U.card,mem_Icc.mpr ⟨card_pos.mpr ⟨i,hiU⟩,by exact_mod_cast hc⟩,?_⟩
  · have hb : (8 : ℝ) ≤ Fintype.card X := by exact_mod_cast hm
    exact_mod_cast (show (2 : ℝ) ≤ len (A a) i by nlinarith)
  · have hh' := mul_le_mul_of_nonneg_right ht hx'.le
    rw [← abs_of_nonneg hx'.le,← abs_mul,abs_of_nonneg hx'.le,sub_mul,mul_assoc,hv,one_mul] at hh'
    exact hh'

section Bound

variable [Fintype I] [Nonempty I]

def Cap (A : I → X → L) (B : ℕ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → #{a | ∃ i, len (A a) i = t} ≤ B

def window (m w j : ℕ) :=
  {t ∈ Icc 2 m | m ≤ j*t+w ∧ j*t ≤ m+w}

theorem window_card (m w j : ℕ) (hj : 1 ≤ j) :
    (window m w j).card ≤ 2*w+1 := by
  let f (t : ℕ) := j*t
  have hh : Set.InjOn f (↑(window m w j)) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hj he
  have hs : (window m w j).image f ⊆ Icc (m-w) (m+w) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h₁,h₂⟩
  rw [← card_image_of_injOn hh]
  exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

def near [DecidableEq I] (A : I → X → L) (w : ℕ) :=
  (Icc 1 8).biUnion fun j => (window (Fintype.card X) w j).biUnion fun t =>
    univ.filter (fun a => ∃ i, len (A a) i = t)

omit [Nonempty X] [Nonempty I] in
theorem near_card [DecidableEq I] {A : I → X → L} {B : ℕ}
    (h : Cap A B) (w : ℕ) : (near A w).card ≤ 8*(2*w+1)*B := by
  refine card_biUnion_le.trans ?_
  apply le_trans (b := ∑ _j ∈ Icc 1 8, (2*w+1)*B)
  · apply sum_le_sum
    intro j hj
    refine card_biUnion_le.trans ?_
    apply le_trans (b := ∑ _ ∈ window (Fintype.card X) w j, B)
    · exact sum_le_sum fun t ht => h t (mem_Icc.mp (mem_filter.mp ht).1).1
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (window_card _ _ _ (mem_Icc.mp hj).1)
  · simp [Nat.card_Icc,mul_assoc]

omit [Nonempty I] in
theorem near_of_dev [DecidableEq I] (A : I → X → L) {a : I} (hm : 8 ≤ Fintype.card X)
    (h : 1/4 ≤ mean A a) {w : ℕ}
    (hd : 72 * dev A a * Fintype.card X ≤ w) : a ∈ near A w := by
  obtain ⟨i,hi,j,hj,hc⟩ := discretize A a hm h
  have hl := abs_le.mp (hc.trans hd)
  have hc' : Fintype.card X ≤ j * len (A a) i + w := by
    exact_mod_cast (show (Fintype.card X : ℝ) ≤ j * (len (A a) i : ℝ) + w by linarith)
  have hd' : j * len (A a) i ≤ Fintype.card X + w := by
    exact_mod_cast (show (j : ℝ) * (len (A a) i : ℝ) ≤ Fintype.card X + (w:ℝ) by linarith)
  exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨len (A a) i,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hi,card_le_univ _⟩,hc',hd'⟩,mem_filter.mpr ⟨mem_univ _,i,rfl⟩⟩⟩

theorem small_mean {A : I → X → L} {B w : ℕ} (hm : 8 ≤ Fintype.card X)
    (h : Cap A B) (hc : 16 * (8*(2*w+1)*B) ≤ Fintype.card I)
    {e : ℝ} (he : 0 < e) (hw : 72*e*Fintype.card X ≤ w) (hv : variance A ≤ e^2/16) :
    (𝔼 a, mean A a) ≤ 3/8 := by
  classical
  have hh (a : I) : e^2 * mean A a ≤
      e^2/4 + (if a ∈ near A w then e^2 else 0) + 𝔼 x, fluct A x a ^2 := by
    have hu : mean A a ≤ 1 := expect_le univ_nonempty fun x _ => (size_mem A x a).2
    have hn := expect_nonneg (s := univ) (fun x _ => sq_nonneg (fluct A x a))
    split
    · nlinarith
    next ha =>
      by_cases hl : 1/4 ≤ mean A a
      · have hd : e ≤ dev A a := by
          by_contra! hlt
          exact ha (near_of_dev A hm hl (le_trans
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hw))
        have hd' : dev A a ^2 ≤ 𝔼 x, fluct A x a ^2 := by
          simpa [dev] using jensen (fun x => |fluct A x a|)
        nlinarith
      · nlinarith
  have hcnt : (𝔼 a, if a ∈ near A w then e^2 else 0) ≤ e^2/16 := by
    rw [Fintype.expect_eq_sum_div_card,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hi : 16*((near A w).card : ℝ) ≤ Fintype.card I := by
      exact_mod_cast (Nat.mul_le_mul_left 16 (near_card h w)).trans hc
    nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg e)]
  have hs := expect_le_expect (s := univ) (fun a _ => hh a)
  rw [← mul_expect,expect_add_distrib,expect_add_distrib,Fintype.expect_const] at hs
  unfold variance at hv
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  nlinarith



omit [Fintype L] in
theorem combined_mean {P Q : I → X → L} (h : Gram P Q) :
    1 ≤ (𝔼 i, mean P i) + 𝔼 i, mean Q i := by
  have hh (x y : X) : 1 ≤ (𝔼 i, (agree (P i) x y + agree (Q i) x y)) := by
    by_cases hxy : x = y
    · subst y
      simp [agree]
    · exact (h x y hxy).ge
  have hs : 1 ≤ 𝔼 x, 𝔼 y, 𝔼 i, (agree (P i) x y + agree (Q i) x y) :=
    le_expect univ_nonempty fun x _ => le_expect univ_nonempty fun y _ => hh x y
  unfold mean size
  simp_rw [← expect_add_distrib]
  rw [expect_comm]
  have hu (x) : (𝔼 i, 𝔼 y, (agree (P i) x y + agree (Q i) x y)) =
      𝔼 y, 𝔼 i, (agree (P i) x y + agree (Q i) x y) := expect_comm _ _ _
  simp_rw [hu]
  exact hs

end Bound

section Matched

variable {K : Type} [Field K] [Fintype K] {u : X → K} {A B : K → X → L}

def weights (u : X → K) (s : K) (x : X) := s*u x

omit [Fintype X] [Nonempty X] [Fintype K] in
theorem difference_weights (hu : Function.Injective u) : Difference (weights u) := by
  intro x y hxy
  have hn := sub_ne_zero.mpr (hu.ne hxy)
  simp_rw [weights,← mul_sub]
  exact (Equiv.mulRight₀ _ hn).bijective

omit [Fintype X] [Nonempty X] [Fintype K] [Fintype L] in
theorem split_inverse (hu : Function.Injective u) (h : Split A B (weights u)) :
    Split (fun t => B t⁻¹) (fun t => A t⁻¹) (weights u) := by
  intro x y hxy s
  rw [add_comm]
  have he : weights u ((weights u s x-weights u s y)⁻¹) x -
      weights u ((weights u s x-weights u s y)⁻¹) y = s⁻¹ := by
    have hn := sub_ne_zero.mpr (hu.ne hxy)
    simp only [weights,← mul_sub]
    by_cases hs : s = 0
    · simp [hs]
    · field_simp
  simpa only [he] using h x y hxy ((weights u s x-weights u s y)⁻¹)

theorem matched_variance (hu : Function.Injective u) (h : Split A B (weights u))
    (ha : ∀ x, fluct A x 0 = 0) (hb : ∀ x, fluct B x 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : 4*delta X ≤ r^2) :
    variance A ^2 ≤ ((Fintype.card K : ℝ)/Fintype.card X)*(r+delta X) ∧
    variance B ^2 ≤ ((Fintype.card K : ℝ)/Fintype.card X)*(r+delta X) := by
  have hw : ∀ s, s ≠ 0 → Function.Injective (weights u s) :=
    fun s hs x y he => hu (mul_left_cancel₀ hs he)
  have hz : ∀ x, weights u 0 x = 0 := by simp [weights]
  have hz' : ∀ x, fluct (fun s : K => B s⁻¹) x 0 = 0 := by
    intro x
    simpa [fluct,size] using hb x
  have he : variance (fun s : K => B s⁻¹) = variance B :=
    Fintype.expect_equiv (Equiv.inv K) _ _ (fun _ => rfl)
  refine ⟨variance_bound (difference_weights hu) h ha hw hz hr hr',?_⟩
  rw [← he]
  exact variance_bound (difference_weights hu) (split_inverse hu h) hz' hw hz hr hr'


theorem partition_obstruction (M D : ℕ) :
    ∃ n₀ : ℕ, ∀ {X K L : Type} [Fintype X] [Nonempty X] [Field K] [Fintype K]
      [Fintype L] [DecidableEq L] {u : X → K} (_ : Function.Injective u)
      {A B : K → X → L}, n₀ ≤ Fintype.card X → Fintype.card K ≤ D * Fintype.card X →
      (∀ x, fluct A x 0 = 0) → (∀ x, fluct B x 0 = 0) →
      Cap A M → Cap B M → ¬ Split A B (weights u) := by
  let d := 1024 * (M+1)
  have hd : 0 < d := by unfold d; omega
  let e : ℝ := 1/(144*d)
  have he : 0 < e := by unfold e; positivity
  let r : ℝ := (e^2/16)^2/(2*(D+1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max (4/r^2) (1/r))
  refine ⟨max d k,?_⟩
  intro X K L _ _ _ _ _ _ u hu A B hn hsize ha hb hA hB h
  have hn' : d ≤ Fintype.card X := (le_max_left _ _).trans hn
  have hm : 8 ≤ Fintype.card X := by unfold d at hn'; omega
  have hx : (0 : ℝ) < Fintype.card X := by positivity
  have hk' : max (4/r^2) (1/r) ≤ Fintype.card X :=
    hk.le.trans (by exact_mod_cast (show k ≤ Fintype.card X from (le_max_right _ _).trans hn))
  have hr₁ : 4*delta X ≤ r^2 := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hr)).mp (le_of_max_le_left hk')
    rw [delta,← mul_div_assoc,div_le_iff₀ hx]
    nlinarith
  have hr₂ : delta X ≤ r := by
    have hh := (div_le_iff₀ hr).mp (le_of_max_le_right hk')
    rw [delta,div_le_iff₀ hx]
    nlinarith
  have hv := matched_variance hu h ha hb hr.le hr₁
  have hq : (Fintype.card K : ℝ)/Fintype.card X ≤ D+1 := by
    have hh : (Fintype.card K : ℝ) ≤ D*(Fintype.card X : ℝ) := by exact_mod_cast hsize
    rw [div_le_iff₀ hx]
    nlinarith
  have ht : ((Fintype.card K : ℝ)/Fintype.card X)*(r+delta X) ≤ (e^2/16)^2 := by
    have hid : (D+1 : ℝ)*(r+r) = (e^2/16)^2 := by unfold r; field_simp; ring
    exact (mul_le_mul hq (add_le_add le_rfl hr₂)
      (by unfold delta; positivity) (by positivity)).trans hid.le
  let w := Fintype.card X / d
  have hw₁ : d*w ≤ Fintype.card X := Nat.mul_div_le _ _
  have hw₂ : Fintype.card X ≤ 2*d*w := by
    have h₁ : 1 ≤ w := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
    have h₂ := Nat.lt_mul_div_succ (Fintype.card X) hd
    change Fintype.card X < d*(w+1) at h₂
    nlinarith
  have hc : 16 * (8*(2*w+1)*M) ≤ Fintype.card K := by
    apply le_trans _ (Fintype.card_le_of_injective u hu)
    unfold d at hw₁ hn'
    nlinarith
  have hw : 72 * e * Fintype.card X ≤ w := by
    have hh : (Fintype.card X : ℝ) ≤ 2*d*(w:ℝ) := by exact_mod_cast hw₂
    unfold e
    field_simp
    nlinarith
  have h₁ := small_mean hm hA hc he hw (le_of_sq_le_sq (hv.1.trans ht) (by positivity))
  have h₂ := small_mean hm hB hc he hw (le_of_sq_le_sq (hv.2.trans ht) (by positivity))
  linarith [combined_mean (split_gram (difference_weights hu) h)]

end Matched
end Colors

end Design734
