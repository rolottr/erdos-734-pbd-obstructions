import Mathlib

open Finset
open scoped BigOperators

namespace Design734
namespace Mixing

variable {X G : Type} [Fintype X] [Nonempty X] [Fintype G] [AddCommGroup G]

def Bit (a : ℝ) : Prop := a = 0 ∨ a = 1

theorem Bit.nn {a : ℝ} (h : Bit a) : 0 ≤ a := by rcases h with rfl|rfl <;> norm_num

theorem Bit.le {a : ℝ} (h : Bit a) : a ≤ 1 := by rcases h with rfl|rfl <;> norm_num

theorem Bit.sq {a : ℝ} (h : Bit a) : a^2 = a := by rcases h with rfl|rfl <;> norm_num

noncomputable def avg (D : X → G → ℝ) (b : G) := 𝔼 x, D x b

noncomputable def delta (X : Type) [Fintype X] := 1/(Fintype.card X : ℝ)

omit [Nonempty X] in
theorem diag [DecidableEq X] (x : X) (c : ℝ) :
    (𝔼 y, if y = x then c else 0) = c*delta X := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [delta,div_eq_mul_inv]

omit [Fintype X] [Nonempty X] in
theorem shift (f : G → ℝ) (a : G) : (𝔼 b, f (b+a)) = 𝔼 b, f b :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

def Valid (D E : X → G → ℝ) (d : X → X → G) : Prop :=
  (∀ x b, Bit (D x b)) ∧ (∀ x b, Bit (E x b)) ∧ (∀ x y, d x y = d y x) ∧
  ∀ x y, x ≠ y → ∀ b, D x b*D y b + E x (b+d x y)*E y (b+d x y) = 1

variable {D E : X → G → ℝ} {d : X → X → G}

omit [Nonempty X] [Fintype X] in
theorem Valid.gram (h : Valid D E d) (x y : X) (hne : x ≠ y) :
    (𝔼 b, (D x b*D y b + E x b*E y b)) = 1 := by
  rw [expect_add_distrib,← shift (fun b => E x b*E y b) (d x y),← expect_add_distrib]
  simp_rw [h.2.2.2 x y hne]
  exact Fintype.expect_const _

omit [Nonempty X] [Fintype X] [Fintype G] in
theorem Valid.reverse (h : Valid D E d) : Valid E D (fun x y => -d x y) := by
  refine ⟨h.2.1,h.1,fun x y => congrArg Neg.neg (h.2.2.1 x y),?_⟩
  intro x y he b
  simpa [add_comm] using h.2.2.2 x y he (b + -d x y)

theorem energy (h : Valid D E d) (v : X → ℝ) (hv : ∀ x, |v x| ≤ 2)
    (hz : (𝔼 x, v x) = 0) :
    (𝔼 b, (𝔼 x, v x*D x b)^2) ≤ 4*delta X := by
  classical
  let w (x y : X) (b : G) := D x b*D y b + E x b*E y b
  have hh (x y : X) :
      (𝔼 b, v x * v y * w x y b) ≤ v x * v y + if y=x then 4 else 0 := by
    rw [← mul_expect]
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl,← sq]
      have ht : (𝔼 b, w x x b) ≤ 2 := by
        apply expect_le univ_nonempty
        intro b _
        unfold w
        rw [← sq,← sq,(h.1 x b).sq,(h.2.1 x b).sq]
        linarith [(h.1 x b).le,(h.2.1 x b).le]
      have ha := abs_le.mp (hv x)
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (v x))]
    · rw [ite_eq_right (Ne.symm hxy),add_zero]
      exact le_of_eq (by unfold w; rw [h.gram x y hxy,mul_one])
  have he (b : G) : (𝔼 x, v x*D x b)^2 + (𝔼 x, v x*E x b)^2 =
      𝔼 x, 𝔼 y, v x*v y*w x y b := by
    rw [sq,sq,expect_mul_expect,expect_mul_expect,← expect_add_distrib]
    apply expect_congr rfl
    intro x _
    rw [← expect_add_distrib]
    apply expect_congr rfl
    intro y _
    unfold w
    ring
  have hs := expect_le_expect (s := univ) (fun x _ =>
    expect_le_expect (s := univ) (fun y _ => hh x y))
  have hs' : (𝔼 x, 𝔼 y, 𝔼 b, v x*v y*w x y b) ≤ 4*delta X := by
    simpa only [expect_add_distrib,← mul_expect,diag,hz,mul_zero,zero_add,Fintype.expect_const] using hs
  have he' : (𝔼 b, ((𝔼 x, v x*D x b)^2 + (𝔼 x, v x*E x b)^2)) ≤ 4*delta X := by
    simp_rw [he]
    rw [expect_comm]
    refine le_trans (le_of_eq ?_) hs'
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [expect_add_distrib] at he'
  exact le_trans (le_add_of_nonneg_right (expect_nonneg (fun _ _ => sq_nonneg _))) he'

def Centered (D : X → G → ℝ) (s : ℝ) : Prop :=
  ∀ H : G → ℝ, (∀ b, |H b| ≤ 1) →
    (𝔼 x, |𝔼 b, (D x b - avg D b)*H b|) ≤ s

theorem centered (h : Valid D E d) {s : ℝ} (hs : 0 ≤ s) (hs' : 4*delta X ≤ s^2) :
    Centered D s := by
  intro H hH
  let f (x : X) := 𝔼 b, (D x b - avg D b)*H b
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
  have he : (𝔼 x, |f x|) = 𝔼 b, (𝔼 x, v x*D x b)*H b := by
    simp_rw [h₁]
    unfold f
    simp_rw [mul_expect]
    rw [expect_comm]
    apply expect_congr rfl
    intro b _
    simp only [v,avg,sub_mul,mul_sub,expect_sub_distrib,← mul_assoc,← expect_mul,← mul_expect]
  have hw : (𝔼 b, H b^2) ≤ 1 := by
    apply expect_le univ_nonempty
    intro b _
    have := abs_le.mp (hH b)
    nlinarith
  change (𝔼 x, |f x|) ≤ s
  rw [he]
  have hc := expect_mul_sq_le_sq_mul_sq univ (fun b => 𝔼 x, v x*D x b) H
  have hn := energy h v hv hz
  have hh := hc.trans ((mul_le_of_le_one_right
    (expect_nonneg (fun _ _ => sq_nonneg _)) hw).trans (hn.trans hs'))
  nlinarith




def Dense (v : X → G) (C : ℝ) : Prop :=
  ∀ f : G → ℝ, (∀ a, 0 ≤ f a) → (𝔼 y, f (v y)) ≤ C*(𝔼 a, f a)

omit [Nonempty X] in
theorem Dense.neg {v : X → G} {C : ℝ} (h : Dense v C) :
    Dense (fun x => -v x) C := by
  intro f hf
  have hh := h (fun a => f (-a)) (fun a => hf _)
  rw [show (𝔼 a, f (-a)) = 𝔼 a, f a from
    Fintype.expect_equiv (Equiv.neg G) _ _ (fun _ => rfl)] at hh
  exact hh

noncomputable def smooth (v : X → G) (V : G → ℝ) (b : G) := 𝔼 z, V (b+v z)

omit [Nonempty X] in
theorem power_mix {C s : ℝ} (hc : 0 ≤ C) (hD : Centered D s)
    (t v : X → G) (hd : Dense v C) (V : G → ℝ) (hV : ∀ b, |V b| ≤ 1) (k : ℕ)
    (H : G → ℝ) (hH : ∀ b, |H b| ≤ 1) :
    (𝔼 y, |𝔼 b, (D y b - avg D b) * (H b*(smooth v V (b+t y))^k)|) ≤ C^k*s := by
  induction k generalizing H with
  | zero => simpa using hD H hH
  | succ k ih =>
    let f (y : X) (a : G) := 𝔼 b,
      (D y b - avg D b) * ((H b*V (b+a))*(smooth v V (b+t y))^k)
    have hh (y : X) :
        (𝔼 b, (D y b - avg D b) * (H b*(smooth v V (b+t y))^(k+1))) =
          𝔼 z, f y (t y+v z) := by
      unfold f
      rw [expect_comm (f := fun z b => (D y b - avg D b) *
        ((H b*V (b+(t y+v z)))*(smooth v V (b+t y))^k))]
      apply expect_congr rfl
      intro b _
      rw [pow_succ]
      simp only [← add_assoc,← mul_expect,← expect_mul,smooth]
      ring
    simp_rw [hh]
    have hb (y : X) : |𝔼 z, f y (t y+v z)| ≤ C * 𝔼 a, |f y a| := by
      refine (abs_expect_le _ _).trans ?_
      have hh' := hd (fun a => |f y (a+t y)|) (fun _ => abs_nonneg _)
      rw [shift (fun a => |f y a|)] at hh'
      simpa only [add_comm (t y)] using hh'
    refine (expect_le_expect (fun y _ => hb y)).trans ?_
    rw [← mul_expect,expect_comm,pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    apply expect_le univ_nonempty
    intro a _
    exact ih (fun b => H b*V (b+a)) (fun b => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hV _)).trans (hH _))



theorem power_gap {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) :
    t^k * (1-t) ≤ 1/(k+1:ℝ) := by
  have hh (n : ℕ) : (n:ℝ) * (t^n*(1-t)) ≤ 1-t^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)*t^n*(1-t) from
        mul_nonneg (by positivity) (sub_nonneg.mpr h1))
      rw [Nat.cast_add_one,pow_succ]
      nlinarith [mul_nonneg (pow_nonneg ht n) (sq_nonneg (1-t))]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hh k,pow_nonneg ht (k+1),pow_succ t k]

omit [Fintype G] in
theorem smooth_bounds (h : Valid D E d) (x : X) (b : G) :
    0 ≤ smooth (d x) (E x) b ∧ smooth (d x) (E x) b ≤ 1 :=
  ⟨expect_nonneg (fun _ _ => (h.2.1 _ _).nn),
    expect_le univ_nonempty (fun _ _ => (h.2.1 _ _).le)⟩

omit [Fintype G] in
theorem slack (h : Valid D E d) (k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hu' : delta X + 2/(k+1:ℝ) ≤ u^2) (b : G) :
    (𝔼 x, D x b * (smooth (d x) (E x) b)^k) ≤ u := by
  classical
  let T (x : X) := smooth (d x) (E x) b
  let w (x : X) := D x b * (T x)^k
  let a (x y : X) := w x * (1 - E x (b+d x y))
  have hw (x : X) : 0 ≤ w x ∧ w x ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := smooth_bounds h x b
    exact ⟨mul_nonneg (h.1 _ _).nn (pow_nonneg h₁ _),
      (mul_le_of_le_one_left (pow_nonneg h₁ _) (h.1 _ _).le).trans (pow_le_one₀ h₁ h₂)⟩
  have ha (x y : X) : 0 ≤ a x y :=
    mul_nonneg (hw x).1 (sub_nonneg.mpr (h.2.1 _ _).le)
  have he (x y : X) : w x*w y ≤ a x y+a y x + if y=x then 1 else 0 := by
    by_cases hxy : y = x
    · rw [ite_eq_left hxy]
      have ht := mul_le_of_le_one_right (hw x).1 (hw y).2
      linarith [(hw x).2,ha x y,ha y x]
    rw [ite_eq_right hxy,add_zero]
    by_cases hx : D x b = 0
    · rw [show w x = 0 by simp [w,hx],zero_mul]
      exact add_nonneg (ha _ _) (ha _ _)
    by_cases hy : D y b = 0
    · rw [show w y = 0 by simp [w,hy],mul_zero]
      exact add_nonneg (ha _ _) (ha _ _)
    have h₁ := h.2.2.2 x y (Ne.symm hxy) b
    rw [(show D x b = 0 ∨ D x b = 1 from h.1 x b).resolve_left hx,(show D y b = 0 ∨ D y b = 1 from h.1 y b).resolve_left hy,one_mul] at h₁
    rcases mul_eq_zero.mp (show E x (b+d x y)*E y (b+d x y) = 0 by linarith) with hl|hr
    · have h₂ : a x y = w x := by simp [a,hl]
      rw [h₂]
      exact (mul_le_of_le_one_right (hw x).1 (hw y).2).trans (le_add_of_nonneg_right (ha _ _))
    · have h₂ : a y x = w y := by unfold a; rw [h.2.2.1 y x]; simp [hr]
      rw [h₂]
      exact (mul_le_of_le_one_left (hw y).1 (hw x).2).trans (le_add_of_nonneg_left (ha _ _))
  have hh (x : X) : (𝔼 y, a x y) ≤ 1/(k+1:ℝ) := by
    have ht := smooth_bounds h x b
    have hz : (𝔼 y, a x y) = w x * (1 - T x) := by
      unfold a
      rw [← mul_expect,expect_sub_distrib,Fintype.expect_const]
      rfl
    rw [hz]
    unfold w
    rw [mul_assoc]
    exact (mul_le_of_le_one_left
      (mul_nonneg (pow_nonneg ht.1 _) (sub_nonneg.mpr ht.2)) (h.1 x b).le).trans
      (power_gap ht.1 ht.2 k)
  have hs := expect_le_expect (s := univ) (fun x _ =>
    expect_le_expect (s := univ) (fun y _ => he x y))
  simp only [expect_add_distrib,diag,one_mul,Fintype.expect_const] at hs
  rw [← expect_mul_expect,← sq,expect_comm (f := fun x y => a y x)] at hs
  have hh' := expect_le (s := univ) univ_nonempty (fun x _ => hh x)
  change (𝔼 x, w x) ≤ u
  rw [show (2:ℝ)/(k+1:ℝ) = 2*(1/(k+1:ℝ)) by ring] at hu'
  nlinarith



omit [Nonempty X] [Fintype X] [Fintype G] in
theorem no_pair (h : Valid D E d) (x y : X) (hne : x ≠ y) (b : G)
    (hx : D x b = 0) : E x (b+d x y) = 1 ∧ E y (b+d x y) = 1 := by
  have hh := h.2.2.2 x y hne b
  rw [hx,zero_mul,zero_add] at hh
  rcases h.2.1 x (b+d x y) with h₁|h₁ <;> rcases h.2.1 y (b+d x y) with h₂|h₂ <;>
    simp_all

omit [Fintype G] in
theorem dominates (h : Valid D E d) (k : ℕ) (x : X) (b : G) :
    1-D x b ≤ (smooth (d x) (E x) b)^k + k * delta X := by
  classical
  have ht := smooth_bounds h x b
  have hg : 0 ≤ delta X := by unfold delta; positivity
  rcases h.1 x b with hx|hx
  · have hh (y : X) : 1-E x (b+d x y) ≤ if y=x then 1 else 0 := by
      split
      · linarith [(h.2.1 x (b+d x y)).nn]
      next hy => rw [(no_pair h x y (Ne.symm hy) b hx).1,sub_self]
    have hs := expect_le_expect (s := univ) (fun y _ => hh y)
    rw [expect_sub_distrib,Fintype.expect_const,diag,one_mul] at hs
    change 1-smooth (d x) (E x) b ≤ delta X at hs
    rw [hx,sub_zero]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_add_one]
      have h₁ := mul_le_mul_of_nonneg_left hs (pow_nonneg ht.1 k)
      have h₂ := mul_le_of_le_one_left hg (pow_le_one₀ ht.1 ht.2 (n := k))
      linarith
  · rw [hx,sub_self]
    exact add_nonneg (pow_nonneg ht.1 _) (mul_nonneg (Nat.cast_nonneg _) hg)

omit [Fintype G] [AddCommGroup G] in
theorem avg_bounds (hD : ∀ x b, Bit (D x b)) (b : G) :
    0 ≤ avg D b ∧ avg D b ≤ 1 :=
  ⟨expect_nonneg (fun _ _ => (hD _ _).nn),
    expect_le univ_nonempty (fun _ _ => (hD _ _).le)⟩

omit [Nonempty X] in
theorem weighted_mix (h : Valid D E d) {C s : ℝ} (hc : 0 ≤ C) (hE : Centered E s)
    (hden : ∀ x, Dense (d x) C) (x : X) (k : ℕ) :
    (𝔼 y, 𝔼 b, (smooth (d x) (E x) b)^k * (E y (b+d x y)-avg E (b+d x y))) ≤ C^k*s := by
  have hh := power_mix hc hE (fun y => -d x y) (d x) (hden x) (E x)
    (fun b => by rw [abs_of_nonneg (h.2.1 x b).nn]; exact (h.2.1 x b).le)
    k (fun _ => 1) (fun _ => by norm_num)
  refine le_trans (expect_le_expect ?_) hh
  intro y _
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  rw [← shift (fun b => (E y b - avg E b) * (1*(smooth (d x) (E x) (b + -d x y))^k))
    (d x y)]
  simp only [add_neg_cancel_right,one_mul,mul_comm]

theorem partial_mix (h : Valid D E d) {C s u : ℝ} (hc : 0 ≤ C) (hE : Centered E s)
    (hden : ∀ x, Dense (d x) C) (k : ℕ) (hu : 0 ≤ u)
    (hu' : delta X + 2/(k+1:ℝ) ≤ u^2) :
    (𝔼 x, 𝔼 y, 𝔼 b, (1-D x b)*(1-avg E (b+d x y))) ≤
      C^k*s + u + (k+1:ℝ)*delta X := by
  classical
  let T (x : X) (b : G) := (smooth (d x) (E x) b)^k
  have hs (x y : X) (b : G) :
      (1-D x b)*(1-avg E (b+d x y)) ≤
        T x b*(E y (b+d x y)-avg E (b+d x y)) + D x b*T x b +
          (if y=x then 1 else 0) + k*delta X := by
    have hg : 0 ≤ delta X := by unfold delta; positivity
    have ht := smooth_bounds h x b
    have ht' : 0 ≤ T x b := pow_nonneg ht.1 _
    have ht'' : T x b ≤ 1 := pow_le_one₀ ht.1 ht.2
    have he := avg_bounds h.2.1 (b+d x y)
    have ha := mul_le_mul_of_nonneg_right (dominates h k x b) (sub_nonneg.mpr he.2)
    have hb := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hg) he.1
    have hh : T x b*(1 - E y (b+d x y)) ≤ D x b*T x b + (if y=x then 1 else 0) := by
      have hh' := mul_nonneg ht' (h.2.1 y (b+d x y)).nn
      split
      · linarith [mul_nonneg (h.1 x b).nn ht']
      next hy =>
        rcases h.1 x b with hx|hx
        · rw [hx,(no_pair h x y (Ne.symm hy) b hx).2]
          simp
        · rw [hx]
          linarith
    unfold T at hh ⊢
    linarith
  have hv (x : X) := expect_le_expect (s := univ) (fun y _ =>
    expect_le_expect (s := univ) (fun b _ => hs x y b))
  have hv' (x : X) : (𝔼 y, 𝔼 b, (1-D x b)*(1-avg E (b+d x y))) ≤
      C^k*s + (𝔼 b, D x b*T x b) + delta X + k * delta X := by
    refine (hv x).trans ?_
    simp only [expect_add_distrib,Fintype.expect_const,diag,one_mul]
    exact add_le_add_left (add_le_add_left
      (add_le_add_left (weighted_mix h hc hE hden x k) _) _) _
  have hx := expect_le_expect (s := univ) (fun x _ => hv' x)
  simp only [expect_add_distrib,Fintype.expect_const] at hx
  rw [expect_comm (f := fun x b => D x b*T x b)] at hx
  have hh : (𝔼 b, 𝔼 x, D x b*T x b) ≤ u :=
    expect_le univ_nonempty (fun b _ => slack h k hu hu' b)
  linarith

theorem full_mix (h : Valid D E d) {C s u : ℝ} (hc : 0 ≤ C)
    (hs : 0 ≤ s) (hs' : 4*delta X ≤ s^2) (hden : ∀ x, Dense (d x) C) (k : ℕ)
    (hu : 0 ≤ u) (hu' : delta X + 2/(k+1:ℝ) ≤ u^2) :
    (𝔼 x, 𝔼 y, 𝔼 b, (1-avg D b)*(1-avg E (b+d x y))) ≤
      C^k*s + u + (k+1:ℝ)*delta X + C*s := by
  let f (x : X) (a : G) := 𝔼 b, (D x b-avg D b)*(1-avg E (b+a))
  have hd : (𝔼 x, 𝔼 y, f x (d x y)) ≤ C*s := by
    have hh (x : X) := (expect_le_expect (s := univ) (fun y _ => le_abs_self (f x (d x y)))).trans
      (hden x (fun a => |f x a|) (fun _ => abs_nonneg _))
    refine (expect_le_expect (fun x _ => hh x)).trans ?_
    rw [← mul_expect,expect_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    apply expect_le univ_nonempty
    intro a _
    exact centered h hs hs' (fun b => 1-avg E (b+a)) (fun b =>
      abs_le.mpr (by constructor <;> linarith [(avg_bounds h.2.1 (b+a)).1,(avg_bounds h.2.1 (b+a)).2]))
  refine le_trans (le_of_eq ?_)
    (add_le_add (partial_mix h hc (centered h.reverse hs hs') hden k hu hu') hd)
  unfold f
  simp_rw [← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro b _
  ring

theorem avg_square (h : Valid D E d) :
    (𝔼 b, ((avg D b)^2+(avg E b)^2)) ≤ 1 + delta X := by
  classical
  have hh (x y : X) : (𝔼 b, (D x b*D y b + E x b*E y b)) ≤ 1 + if y=x then 1 else 0 := by
    split
    next he =>
      subst y
      apply expect_le univ_nonempty
      intro b _
      rw [← sq,← sq,(h.1 x b).sq,(h.2.1 x b).sq]
      exact add_le_add (h.1 x b).le (h.2.1 x b).le
    next he => rw [h.gram x y (Ne.symm he),add_zero]
  have hs := expect_le_expect (s := univ) (fun x _ =>
    expect_le_expect (s := univ) (fun y _ => hh x y))
  simp only [expect_add_distrib,Fintype.expect_const,diag,one_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  rw [expect_add_distrib]
  have he (V : X → G → ℝ) :
      (𝔼 b, (avg V b)^2) = 𝔼 x, 𝔼 y, 𝔼 b, V x b*V y b := by
    simp_rw [avg,sq,expect_mul_expect]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [he,he]

noncomputable def excess (D E : X → G → ℝ) := (𝔼 b, (avg D b+avg E b))-1

theorem near_full (h : Valid D E d) {C s u : ℝ} (hc : 0 ≤ C)
    (hs : 0 ≤ s) (hs' : 4*delta X ≤ s^2) (hden : ∀ x, Dense (d x) C) (k : ℕ)
    (hu : 0 ≤ u) (hu' : delta X + 2/(k+1:ℝ) ≤ u^2) :
    (excess D E)^2 ≤ delta X + 2*(C^k*s + u + (k+1:ℝ)*delta X + C*s) := by
  have he (a : G) : (excess D E)^2 ≤ delta X +
      2 * 𝔼 b, (1-avg D b)*(1-avg E (b+a)) := by
    let V (b : G) := avg D b+avg E (b+a)-1
    have hv : (𝔼 b, V b) = excess D E := by
      unfold V excess
      rw [expect_sub_distrib,expect_add_distrib,shift,Fintype.expect_const,expect_add_distrib]
    have hs : (𝔼 b, V b)^2 ≤ 𝔼 b, V b^2 := by
      simpa using expect_mul_sq_le_sq_mul_sq univ V (fun _ => (1:ℝ))
    rw [hv] at hs
    refine hs.trans ?_
    have hw (b : G) : V b^2 = (avg D b)^2 + (avg E (b+a))^2 - 1 +
        2*((1-avg D b)*(1-avg E (b+a))) := by unfold V; ring
    simp_rw [hw,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect]
    rw [expect_add_distrib,shift (fun b => (avg E b)^2)]
    have hh := avg_square h
    rw [expect_add_distrib] at hh
    linarith
  have ha := le_expect (s := univ) univ_nonempty (fun x _ =>
    le_expect (s := univ) univ_nonempty (fun y _ => he (d x y)))
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect] at ha
  have hh := full_mix h hc hs hs' hden k hu hu'
  linarith

end Mixing


end Design734
