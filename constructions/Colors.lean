import Mixing

open Finset
open scoped BigOperators
open Design734.Mixing

namespace Design734
namespace Colors

variable {X L I : Type} [Fintype X] [Nonempty X] [DecidableEq L]

def agree (c : X → L) (x y : X) : ℝ := if c x = c y then 1 else 0

def tag (c : X → L) (i : L) (x : X) : ℝ := if c x = i then 1 else 0

theorem jensen {Z : Type} [Fintype Z] [Nonempty Z] (f : Z → ℝ) :
    (𝔼 z, f z)^2 ≤ 𝔼 z, f z^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

variable [Fintype L]

omit [Nonempty X] in
theorem gram_exp (c : X → L) (f : X → ℝ) :
    (∑ i, (𝔼 x, f x * tag c i x)^2) =
      𝔼 x, 𝔼 y, f x * f y * agree c x y := by
  simp_rw [sq,expect_mul_expect]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro y _
  rw [sum_eq_single_of_mem (c x) (mem_univ _)]
  · simp [tag,agree,@eq_comm L (c y) (c x)]
  · intro j _ hj
    simp [tag,Ne.symm hj]

omit [Nonempty X] in
theorem partition_bound (c : X → L) (f : X → ℝ) (i : L) :
    (𝔼 x, f x * tag c i x)^2 ≤ 𝔼 x, 𝔼 y, f x * f y * agree c x y := by
  rw [← gram_exp]
  exact single_le_sum (f := fun i => (𝔼 x, f x * tag c i x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem agree_energy (c : X → L) (f : X → ℝ) :
    (𝔼 x, f x * (𝔼 y, agree c x y))^2 ≤
      𝔼 x, 𝔼 y, f x * f y * agree c x y := by
  simp_rw [mul_expect]
  rw [expect_comm]
  exact (jensen _).trans (expect_le univ_nonempty fun y _ => partition_bound c f (c y))

theorem matrix_bound {Z : Type} [Fintype Z] [Nonempty Z] (c : X → L)
    (u : X → Z) (hu : Function.Injective u) (M : X → Z → ℝ) :
    (𝔼 y, 𝔼 x, M x (u y)*agree c x y)^2 ≤
      ((Fintype.card Z : ℝ)/Fintype.card X) *
      (𝔼 x, 𝔼 y, |𝔼 z, M x z*M y z|) := by
  classical
  let V (z : Z) := 𝔼 x, 𝔼 y, M x z*M y z*agree c x y
  have hn (z) : 0 ≤ V z :=
    (sq_nonneg _).trans (partition_bound c (fun x => M x z) (c (Classical.arbitrary X)))
  have hh : (𝔼 y, V (u y)) ≤ ((Fintype.card Z : ℝ)/Fintype.card X) * (𝔼 z, V z) := by
    have hh : (∑ y, V (u y)) ≤ ∑ z, V z := by
      rw [← sum_image hu.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hn z)
    simp only [Fintype.expect_eq_sum_div_card]
    refine le_trans (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) (le_of_eq ?_)
    have hz : (Fintype.card Z : ℝ) ≠ 0 := by positivity
    field_simp
  have ht : (𝔼 z, V z) ≤ 𝔼 x, 𝔼 y, |𝔼 z, M x z*M y z| := by
    unfold V
    rw [expect_comm]
    apply expect_le_expect
    intro x _
    rw [expect_comm]
    apply expect_le_expect
    intro y _
    rw [← expect_mul]
    unfold agree
    split <;> simp [le_abs_self]
  refine (jensen _).trans (le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity))))
  exact expect_le_expect fun y _ => partition_bound c (fun x => M x (u y)) (c y)

variable [Fintype I] [Nonempty I]

noncomputable def size (A : I → X → L) (x : X) (i : I) := 𝔼 y, agree (A i) x y

noncomputable def fluct (A : I → X → L) (x : X) (i : I) :=
  size A x i - 𝔼 y, size A y i

omit [Fintype L] [Fintype I] [Nonempty I] in
theorem size_mem (A : I → X → L) (x : X) (i : I) :
    0 ≤ size A x i ∧ size A x i ≤ 1 := by
  exact ⟨expect_nonneg fun _ _ => by unfold agree; split <;> norm_num,
    expect_le univ_nonempty fun _ _ => by unfold agree; split <;> norm_num⟩

omit [Fintype L] [Fintype I] [Nonempty I] in
theorem fluct_abs (A : I → X → L) (x : X) (i : I) : |fluct A x i| ≤ 1 := by
  have h := size_mem A x i
  have h₁ := expect_nonneg (s := univ) (fun y _ => (size_mem A y i).1)
  have h₂ := expect_le univ_nonempty (fun y _ => (size_mem A y i).2)
  unfold fluct
  rw [abs_le]
  constructor <;> linarith

def Gram (A B : I → X → L) : Prop :=
  ∀ x y, x ≠ y → (𝔼 a, (agree (A a) x y + agree (B a) x y)) = 1

variable {A B : I → X → L}

theorem energy (h : Gram A B) (v : X → ℝ) (hv : ∀ x, |v x| ≤ 2)
    (hz : (𝔼 x, v x) = 0) :
    (𝔼 i, (𝔼 x, v x * size A x i)^2) ≤ 4*delta X := by
  classical
  let W (x y : X) (i : I) := agree (A i) x y + agree (B i) x y
  have hp (i : I) :
      (𝔼 x, v x * size A x i)^2 ≤ 𝔼 x, 𝔼 y, v x*v y*W x y i := by
    have hn := (sq_nonneg _).trans (agree_energy (B i) v)
    unfold W
    simp_rw [mul_add,expect_add_distrib]
    exact (agree_energy (A i) v).trans (le_add_of_nonneg_right hn)
  have hh (x y : X) :
      (𝔼 i, v x*v y*W x y i) ≤ v x*v y + if y=x then 4 else 0 := by
    rw [← mul_expect]
    by_cases hxy : x = y
    · subst y
      simp only [W,agree,ite_true,Fintype.expect_const]
      have := abs_le.mp (hv x)
      nlinarith
    · rw [ite_eq_right (Ne.symm hxy),add_zero]
      exact le_of_eq (by unfold W; rw [h x y hxy,mul_one])
  have hs := expect_le_expect (s := univ) (fun x _ =>
    expect_le_expect (s := univ) (fun y _ => hh x y))
  have hs' : (𝔼 x, 𝔼 y, 𝔼 i, v x*v y*W x y i) ≤ 4*delta X := by
    simpa only [expect_add_distrib,← mul_expect,Mixing.diag,hz,mul_zero,zero_add,Fintype.expect_const] using hs
  refine le_trans (expect_le_expect (fun i _ => hp i)) ?_
  rw [expect_comm]
  refine le_trans (le_of_eq ?_) hs'
  exact expect_congr rfl fun _ _ => expect_comm _ _ _



theorem centered (h : Gram A B) {s : ℝ} (hs : 0 ≤ s) (hs' : 4*delta X ≤ s^2) :
    ∀ H : I → ℝ, (∀ b, |H b| ≤ 1) → (𝔼 x, |𝔼 b, fluct A x b * H b|) ≤ s := by
  intro H hH
  let f (x : X) := 𝔼 b, (size A x b - (𝔼 y, size A y b))*H b
  let u (x : X) : ℝ := if f x < 0 then -1 else 1
  let v (x : X) := u x - 𝔼 y, u y
  have hu (x : X) : |u x| ≤ 1 := by unfold u; split <;> norm_num
  have hu' : |𝔼 x, u x| ≤ 1 :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty (fun x _ => hu x))
  have hv (x : X) : |v x| ≤ 2 := by
    unfold v
    exact (abs_sub _ _).trans (by linarith [hu x])
  have hz : (𝔼 x, v x) = 0 := by simp [v,expect_sub_distrib]
  have h₁ (x : X) : |f x| = u x * f x := by
    unfold u
    split
    next ht => simp [abs_of_neg ht]
    next ht => simp [abs_of_nonneg (le_of_not_gt ht)]
  have he : (𝔼 x, |f x|) = 𝔼 b, (𝔼 x, v x*size A x b)*H b := by
    simp_rw [h₁]
    unfold f
    simp_rw [mul_expect]
    rw [expect_comm]
    apply expect_congr rfl
    intro b _
    simp only [v,sub_mul,mul_sub,expect_sub_distrib,← mul_assoc,← expect_mul,← mul_expect]
  have hw : (𝔼 b, H b^2) ≤ 1 := by
    apply expect_le univ_nonempty
    intro b _
    have := abs_le.mp (hH b)
    nlinarith
  change (𝔼 x, |f x|) ≤ s
  rw [he]
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun b => 𝔼 x, v x*size A x b) H
  have hn := energy h v hv hz
  have hh := hc.trans ((mul_le_of_le_one_right
    (expect_nonneg (fun _ _ => sq_nonneg _)) hw).trans (hn.trans hs'))
  nlinarith


section Difference

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {P Q : G → X → L} {w : G → X → G}

def Difference (w : G → X → G) : Prop :=
  ∀ x y, x ≠ y → Function.Bijective (fun s => w s x - w s y)

def Split (P Q : G → X → L) (w : G → X → G) : Prop :=
  ∀ x y, x ≠ y → ∀ s, agree (P (w s x - w s y)) x y + agree (Q s) x y = 1

omit [Fintype L] [Fintype X] [Nonempty X] in
theorem split_gram (hd : Difference w) (h : Split P Q w) : Gram P Q := by
  intro x y hxy
  let e := Equiv.ofBijective _ (hd x y hxy)
  rw [expect_add_distrib,← Fintype.expect_equiv e (fun s => agree (P (w s x-w s y)) x y)
      (fun a => agree (P a) x y) (fun _ => rfl),← expect_add_distrib]
  simp_rw [h x y hxy,Fintype.expect_const]

noncomputable def mat (P : G → X → L) (w : G → X → G) (s : G) (x : X) (z : G) :=
  fluct P x (w s x-z)

set_option maxHeartbeats 450000 in
theorem covariance (hd : Difference w) (h : Gram P Q)
    {r : ℝ} (hr : 0 ≤ r) (hr' : 4*delta X ≤ r^2) :
    (𝔼 s, 𝔼 x, 𝔼 y, |𝔼 z, mat P w s x z * mat P w s y z|) ≤ r+delta X := by
  classical
  let C (x y : X) (s : G) := |𝔼 z, mat P w s x z * mat P w s y z|
  let J (x y : X) (c : G) := |𝔼 a, fluct P x a * fluct P y (a+c)|
  have hh (x y : X) :
      (𝔼 s, C x y s) ≤ (𝔼 c, J x y c) + if x=y then 1 else 0 := by
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]
      apply le_trans (b := 1)
      · apply expect_le univ_nonempty
        intro s _
        unfold C
        refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
        intro z _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (fluct_abs _ _ _)).trans (fluct_abs _ _ _)
      · exact le_add_of_nonneg_left (expect_nonneg fun _ _ => abs_nonneg _)
    · rw [ite_eq_right hxy,add_zero]
      apply le_of_eq
      apply Fintype.expect_equiv (Equiv.ofBijective _ (hd y x (Ne.symm hxy)))
      intro s
      unfold C J
      congr 1
      apply Fintype.expect_equiv (Equiv.subLeft (w s x))
      intro z
      change fluct P x (w s x-z)*fluct P y (w s y-z) =
        fluct P x (w s x-z)*fluct P y (w s x-z+(w s y-w s x))
      rw [show w s x-z+(w s y-w s x)=w s y-z by abel]
  have hi (y : X) : (𝔼 x, 𝔼 s, C x y s) ≤ r + delta X := by
    have hu := expect_le_expect (s := univ) (fun x _ => hh x y)
    rw [expect_add_distrib,Mixing.diag,one_mul,expect_comm (f := fun x c => J x y c)] at hu
    have hu' (c : G) : (𝔼 x, J x y c) ≤ r :=
      centered h hr hr' (fun a => fluct P y (a+c)) (fun _ => fluct_abs _ _ _)
    exact hu.trans (add_le_add (expect_le univ_nonempty (fun c _ => hu' c)) le_rfl)
  have he (s : G) : (𝔼 x, 𝔼 y, C x y s) = 𝔼 y, 𝔼 x, C x y s := expect_comm _ _ _
  change (𝔼 s, 𝔼 x, 𝔼 y, C x y s) ≤ _
  simp_rw [he]
  rw [expect_comm]
  exact expect_le univ_nonempty fun y _ => by rw [expect_comm]; exact hi y



noncomputable def variance (P : G → X → L) := 𝔼 s, 𝔼 x, (fluct P x s)^2

noncomputable def corr (P Q : G → X → L) (w : G → X → G) (s : G) :=
  𝔼 y, 𝔼 x, mat P w s x (w s y) * agree (Q s) x y

omit [Fintype L] in
theorem variance_eq (hd : Difference w) (h : Split P Q w)
    (hz : ∀ x, fluct P x 0 = 0) : variance P = -(𝔼 s, corr P Q w s) := by
  have hh (x y : X) :
      (𝔼 a, fluct P x a * agree (P a) x y) =
      (𝔼 a, fluct P x a) -
      (𝔼 s, mat P w s x (w s y) * agree (Q s) x y) := by
    by_cases hxy : x = y
    · subst y
      simp [mat,hz,agree]
    · have he (f : G → ℝ) : (𝔼 a, f a) = 𝔼 s, f (w s x-w s y) :=
        Fintype.expect_equiv (Equiv.ofBijective _ (hd x y hxy)).symm _ _ (by
          intro a
          change f a = f ((Equiv.ofBijective _ (hd x y hxy))
            ((Equiv.ofBijective _ (hd x y hxy)).symm a))
          rw [Equiv.apply_symm_apply])
      rw [he,he (fluct P x),← expect_sub_distrib]
      apply expect_congr rfl
      intro s _
      unfold mat
      linear_combination fluct P x (w s x-w s y) * h x y hxy s
  have hz' (a) : (𝔼 x, fluct P x a) = 0 := by simp [fluct,expect_sub_distrib]
  have hi (a) : (𝔼 x, fluct P x a ^2) =
      𝔼 x, 𝔼 y, fluct P x a * agree (P a) x y := by
    have hu (x) : fluct P x a ^2 =
        fluct P x a * size P x a - fluct P x a * 𝔼 y, size P y a := by
      unfold fluct; ring
    simp_rw [hu,expect_sub_distrib,← expect_mul,hz',zero_mul,sub_zero]
    simp_rw [← mul_expect]
    rfl
  unfold variance corr
  simp_rw [hi]
  rw [expect_comm]
  have hxy (x) : (𝔼 a, 𝔼 y, fluct P x a * agree (P a) x y) =
      (𝔼 a, fluct P x a) - 𝔼 y, 𝔼 s, mat P w s x (w s y)*agree (Q s) x y := by
    rw [expect_comm]
    simp_rw [hh,expect_sub_distrib,Fintype.expect_const]
  simp_rw [hxy,expect_sub_distrib]
  rw [expect_comm (f := fun x a => fluct P x a)]
  simp_rw [hz',Fintype.expect_const,zero_sub]
  congr 1
  rw [expect_comm]
  have hc (y) : (𝔼 x, 𝔼 s, mat P w s x (w s y)*agree (Q s) x y) =
      𝔼 s, 𝔼 x, mat P w s x (w s y)*agree (Q s) x y := expect_comm _ _ _
  simp_rw [hc]
  exact expect_comm _ _ _

theorem variance_bound (hd : Difference w) (h : Split P Q w)
    (hz : ∀ x, fluct P x 0 = 0)
    (hw : ∀ s, s ≠ 0 → Function.Injective (w s)) (hw0 : ∀ x, w 0 x = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : 4*delta X ≤ r^2) :
    variance P ^2 ≤ ((Fintype.card G : ℝ)/Fintype.card X)*(r+delta X) := by
  have hc (s : G) : corr P Q w s ^2 ≤ ((Fintype.card G : ℝ)/Fintype.card X) *
      (𝔼 x, 𝔼 y, |𝔼 z, mat P w s x z * mat P w s y z|) := by
    by_cases hs : s = 0
    · have hh : corr P Q w 0 = 0 := by simp [corr,mat,hw0,hz]
      rw [hs,hh]
      exact (by norm_num : (0:ℝ)^2 ≤ 0).trans (mul_nonneg (by positivity)
        (expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _))
    exact matrix_bound (Q s) (w s) (hw s hs) (mat P w s)
  rw [variance_eq hd h hz,neg_sq]
  refine (jensen _).trans ((expect_le_expect (fun s _ => hc s)).trans ?_)
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (covariance hd (split_gram hd h) hr hr') (by positivity)
end Difference
end Colors


end Design734
