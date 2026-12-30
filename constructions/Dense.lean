import Discrepancy
import Ambient

open Finset

namespace Design734
namespace Dense

variable {V X I : Type} [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X]
    {H : Finset (Finset V)} (f : X ↪ V)

def tr (e : Finset V) := univ.filter fun x => f x ∈ e

omit [Fintype V] [DecidableEq X] in
theorem tr_card (e : Finset V) :
    (tr f e).card = (e ∩ univ.map f).card := by
  have he : (tr f e).map f = e ∩ univ.map f := by
    ext x
    simp [tr]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z,rfl⟩
    · rintro ⟨hz,z,rfl⟩
      exact ⟨z,hz,rfl⟩
  rw [← he,card_map]

def active (H : Finset (Finset V)) := H.filter fun e => 2 ≤ (tr f e).card

omit [Fintype V] [DecidableEq X] in
theorem active_inj (hp : H.IsPairwiseBalancedDesign) :
    Set.InjOn (tr f) (↑(active f H)) := by
  intro e he b hb heq
  obtain ⟨he,hc⟩ := mem_filter.mp he
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  have hxb := (mem_filter.mp (show x ∈ tr f b by rw [← heq]; exact hx)).2
  have hyb := (mem_filter.mp (show y ∈ tr f b by rw [← heq]; exact hy)).2
  exact ((pbd_iff H).mp hp |>.2 _ _ (f.injective.ne hxy)).unique
    ⟨he,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩ ⟨(mem_filter.mp hb).1,hxb,hyb⟩

omit [Fintype V] in
theorem image_eq : (active f H).image (tr f) = traceFamily H f := by
  unfold active traceFamily tr
  rw [filter_image]

omit [Fintype V] in
theorem active_large (hp : H.IsPairwiseBalancedDesign)
    (hproper : ∀ e ∈ traceFamily H f, e.card < Fintype.card X)
    (hn : 2 ≤ Fintype.card X) :
    Fintype.card X ≤ (active f H).card := by
  rw [← card_image_of_injOn (active_inj f hp),image_eq]
  exact fisher (trace_pbd hp f) hproper hn

theorem energy (hp : H.IsPairwiseBalancedDesign)
    {p : ℝ} (h : (Fintype.card V : ℝ) * p = Fintype.card X)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {μ L : ℝ}
    (hv : (∑ e ∈ traceFamily H f, ((e.card : ℝ)-μ)^2) ≤ L) :
    ∑ e ∈ active f H, (p*e.card-μ)^2 ≤ 2*((∑ e ∈ H, (e.card:ℝ)) + L) := by
  have hh : (Fintype.card V : ℝ) * p = (univ.map f).card := by simpa using h
  have hu := Discrepancy.subset_energy hp (univ.map f) hh hp₀.le hp₁
  rw [← image_eq,sum_image (active_inj f hp)] at hv
  calc
    _ ≤ ∑ e ∈ active f H, 2*((((e ∩ univ.map f).card : ℝ)-p*e.card)^2 +
        (((tr f e).card : ℝ)-μ)^2) := by
      apply sum_le_sum
      intro e _
      rw [tr_card]
      nlinarith [sq_nonneg (2*((e ∩ univ.map f).card : ℝ) - p*e.card - μ)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hu)
        hv) (by norm_num)

theorem spike (hp : H.IsPairwiseBalancedDesign)
    (hproper : ∀ e ∈ traceFamily H f, e.card < Fintype.card X)
    (hn : 2 ≤ Fintype.card X)
    {p : ℝ} (h : (Fintype.card V : ℝ) * p = Fintype.card X)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {μ L : ℝ}
    (hv : (∑ e ∈ traceFamily H f, ((e.card : ℝ)-μ)^2) ≤ L)
    {M : ℕ} (hm : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M) (w : ℕ) :
    ((Fintype.card X : ℝ) - (2*(w:ℝ)+1)*M)*(p*w)^2 ≤
      2*((∑ e ∈ H, (e.card:ℝ)) + L) := by
  classical
  let S := (active f H).filter fun e => |(e.card : ℝ) - μ/p| ≤ w
  have hs : S ⊆ active f H := filter_subset _ _
  have small := window_bound (hs.trans (filter_subset _ _)) (μ := μ/p) (w := w)
    (fun e he => (mem_filter.mp he).2) hm
  let R := active f H \ S
  have hc : (Fintype.card X : ℝ) - (2*(w:ℝ)+1)*M ≤ R.card := by
    have hh : (S.card : ℝ) ≤ (2*(w:ℝ)+1)*M := by exact_mod_cast small
    have hl : (Fintype.card X : ℝ) ≤ (active f H).card := by
      exact_mod_cast active_large f hp hproper hn
    unfold R
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
    linarith
  calc
    _ ≤ (R.card : ℝ) * (p*w)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = ∑ _ ∈ R, (p*w)^2 := by simp
    _ ≤ ∑ e ∈ R, (p*e.card-μ)^2 := by
      apply sum_le_sum
      intro e he
      obtain ⟨he,hne⟩ := mem_sdiff.mp he
      have hb : (w:ℝ) < |(e.card:ℝ)-μ/p| := lt_of_not_ge
        (fun h => hne (mem_filter.mpr ⟨he,h⟩))
      have hc := mul_lt_mul_of_pos_left hb hp₀
      have hh := abs_mul p ((e.card:ℝ)-μ/p)
      rw [abs_of_pos hp₀,mul_sub,mul_div_cancel₀ _ hp₀.ne'] at hh
      rw [← hh] at hc
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hc.le 2
    _ ≤ ∑ e ∈ active f H, (p*e.card-μ)^2 :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy f hp h hp₀ hp₁ hv


omit [Fintype V] in
theorem codeg (hp : H.IsPairwiseBalancedDesign) (x y : V) (hne : x ≠ y) :
    #{e ∈ H | x ∈ e ∧ y ∈ e} ≤ 1 := by
  rw [card_le_one]
  intro e he b hb
  exact ((pbd_iff H).mp hp |>.2 x y hne).unique (mem_filter.mp he) (mem_filter.mp hb)

theorem flags (hp : H.IsPairwiseBalancedDesign) (k : ℕ) :
    (∑ e ∈ H, e.card) * k ≤ H.card*k^2 + Fintype.card V*(Fintype.card V-1) := by
  have hh (e : Finset V) (_ : e ∈ H) : e.card*k ≤ k^2 + e.card*(e.card-1) := by
    rcases le_or_gt e.card k with h|h
    · nlinarith
    · nlinarith [Nat.mul_le_mul_left e.card (show k ≤ e.card-1 by omega)]
  have he := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul] at he
  exact he.trans (Nat.add_le_add_left (Ambient.pair_total H id (codeg hp)) _)

theorem flag_bound (hp : H.IsPairwiseBalancedDesign) {k C : ℕ}
    (hk : 0 < k) (hk' : Fintype.card V ≤ k^2) (hc : H.card ≤ C*Fintype.card V) :
    ∑ e ∈ H, (e.card:ℝ) ≤ ((C:ℝ)+1)*Fintype.card V*k := by
  have hh : (∑ e ∈ H, e.card) ≤ (C+1)*Fintype.card V*k := by
    apply Nat.le_of_mul_le_mul_right _ hk
    have hn : Fintype.card V-1 ≤ k^2 := by omega
    exact (flags hp k).trans ((Nat.add_le_add (Nat.mul_le_mul_right (k^2) hc)
      (Nat.mul_le_mul_left _ hn)).trans (by apply le_of_eq; ring))
  exact_mod_cast hh

theorem obstruction (hp : H.IsPairwiseBalancedDesign)
    (hproper : ∀ e ∈ traceFamily H f, e.card < Fintype.card X)
    (hn : 2 ≤ Fintype.card X)
    {p : ℝ} (h : (Fintype.card V : ℝ) * p = Fintype.card X)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {A : Finset I} {B : I → Finset X} {r : ℕ} (ha : traceFamily H f ⊆ A.image B)
    (hr : 0 < r) (hdeg : ∀ x : X, #{i ∈ A | x ∈ B i} = r)
    (hpair : ∀ x y : X, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    (hA : A.card ≤ r*r)
    {k C : ℕ} (hk : 0 < k) (hk' : Fintype.card V ≤ k^2) (hc : H.card ≤ C*Fintype.card V)
    {M w : ℕ} (hm : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M)
    (hw : 4*(((C:ℝ)+1)*Fintype.card V*k + (Fintype.card X:ℝ)*r) ≤
      (Fintype.card X:ℝ)*(p*w)^2) :
    Fintype.card X ≤ 2*((2*w+1)*M) := by
  have hv := variance_bound A B ha hr hdeg hpair hA
  have hs := spike f hp hproper hn h hp₀ hp₁ hv hm w
  have ht := flag_bound hp hk hk' hc
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have hl : 0 < (p*w)^2 := by
    have hr' : (0:ℝ) < r := by positivity
    have hpos : (0:ℝ) < 4*(((C:ℝ)+1)*Fintype.card V*k + (Fintype.card X:ℝ)*r) := by positivity
    exact pos_of_mul_pos_right (hpos.trans_le hw) hx.le
  have hh : (Fintype.card X:ℝ) ≤ 2*((2*(w:ℝ)+1)*M) := by
    apply le_of_mul_le_mul_right _ hl
    linarith
  exact_mod_cast hh

end Dense

end Design734
