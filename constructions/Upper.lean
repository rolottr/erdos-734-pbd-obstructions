import Ladder
import Spread

open Finset Filter

namespace Design734
namespace Affine

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def plane (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  translates univ (fun _ : K => univ) (fun b x : K => b*x)

omit [DecidableEq K] in
theorem cover : diffCover univ (fun _ : K => univ) (fun b x : K => b*x) := by
  intro x y hxy d
  have hn := sub_ne_zero.mpr hxy
  refine ⟨d/(x-y),⟨mem_univ _,mem_univ _,mem_univ _,?_⟩,?_⟩
  · rw [← mul_sub,div_mul_cancel₀ _ hn]
  · rintro b ⟨_,_,_,hb⟩
    rw [← mul_sub] at hb
    exact (eq_div_iff hn).mpr hb

theorem plane_pbd (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (plane K).IsPairwiseBalancedDesign := by
  have h : 2 ≤ Fintype.card K := Fintype.one_lt_card
  exact translate_pbd _ _ _ h (by simpa using h) cover

theorem plane_size (e : Finset (K × K)) (he : e ∈ plane K) :
    e.card = Fintype.card K := by
  rcases mem_union.mp he with h|h
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact card_column _
  · obtain ⟨⟨a,c⟩,_,rfl⟩ := mem_image.mp h
    simp

theorem plane_windows (K : Type) [Field K] [Fintype K] [DecidableEq K] (w : ℕ) :
    Windows (plane K) w (Fintype.card K + Fintype.card K ^2) := by
  intro t
  refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
  exact (Nat.add_le_add card_image_le card_image_le).trans (by simp [sq])

theorem finite_upper {n q w : ℕ} (hq : q.Prime)
    (hw : 1 ≤ w) (hlo : (128*w)^4 ≤ n) (hhi : n < (256*w)^4)
    (hq₁ : 8*(128*w)^2 < q) (hq₂ : q ≤ 16*(128*w)^2)
    (hexp : ((q:ℝ)^2+1)^2 < 2^w) :
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
      (#{e ∈ H | e.card = t} : ℝ) ≤
        2^28 * (Real.sqrt n * Real.sqrt (Real.sqrt n)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h₁ : (128*(w:ℝ))^4 ≤ n := by exact_mod_cast hlo
  have h₂ : (n:ℝ) < (256*(w:ℝ))^4 := by exact_mod_cast hhi
  have h₃ : 8*(128*(w:ℝ))^2 < q := by exact_mod_cast hq₁
  have h₄ : (q:ℝ) ≤ 16*(128*(w:ℝ))^2 := by exact_mod_cast hq₂
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hw₀ : 0 < (w:ℝ) := by linarith
  have hq₀ : 0 < (q:ℝ) := by linarith [sq_nonneg (w:ℝ)]
  have hn : (0:ℝ) < n := lt_of_lt_of_le (by positivity) h₁
  have hqN : (q:ℝ) < n := by
    have hh := pow_le_pow_right₀ hw' (show 2 ≤ (4:ℕ) by decide)
    nlinarith only [h₁,h₄,hh,sq_pos_of_pos hw₀]
  let p := (n:ℝ)/(q:ℝ)^2
  have hp : 1/256 ≤ p := by
    unfold p
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h₁,pow_le_pow_left₀ hq₀.le h₄ 2]
  have hp' : p ≤ 1/4 := by
    unfold p
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h₂,pow_le_pow_left₀ (by positivity) h₃.le 2]
  have hp₀ : 0 < p := by linarith
  have hc : Fintype.card (ZMod q) = q := ZMod.card _
  have hc' : (Fintype.card (ZMod q × ZMod q) : ℝ) = (q:ℝ)^2 := by simp [hc,sq]
  have ht (e) (he : e ∈ plane (ZMod q)) : e.card = q := (plane_size e he).trans hc
  have hk : 64*(w:ℝ)^2 ≤ p*(1-p)*q := by
    have hh := mul_le_mul hp (show (3:ℝ)/4 ≤ 1-p by linarith) (by norm_num) hp₀.le
    nlinarith [mul_le_mul_of_nonneg_right hh hq₀.le]
  obtain ⟨H,hpbd,hs,hm⟩ := coarse_thinning (plane_pbd (ZMod q))
    (fun e he => by rw [ht e he]; exact_mod_cast hqN) hp₀ (by linarith)
    (by rw [hc']; unfold p; field_simp) hw (fun e he => by rw [ht e he]; exact hk)
    (plane_windows (ZMod q) w) (by rw [hc']; exact hexp)
  refine ⟨H,hpbd,hs,fun t => (hm t).trans ?_⟩
  rw [hc,Nat.cast_add,Nat.cast_pow]
  have hs₁ : (128*(w:ℝ))^2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by
    rw [← pow_mul]; exact h₁)
  have hs₂ : 128*(w:ℝ) ≤ Real.sqrt (Real.sqrt n) := Real.le_sqrt_of_sq_le hs₁
  have hM : (q:ℝ) + (q:ℝ)^2 ≤ 512*(128*(w:ℝ))^4 := by
    have hh := pow_le_pow_right₀ hw' (show 2 ≤ (4:ℕ) by decide)
    nlinarith only [h₄,hh,pow_le_pow_left₀ hq₀.le h₄ 2,sq_nonneg (w:ℝ)]
  have hterm : 4*((q:ℝ)+(q:ℝ)^2)/(p*w) ≤ 2^26*(128*(w:ℝ))^3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hM,mul_le_mul_of_nonneg_right hp (show 0 ≤ (w:ℝ)^4 by positivity)]
  have hprod := mul_le_mul hs₁ hs₂ (by positivity) (Real.sqrt_nonneg _)
  nlinarith only [hterm,hprod,pow_le_pow_right₀ hw' (show 1 ≤ (3:ℕ) by decide),hw₀]


theorem scale (n : ℕ) (hn : 128^4 ≤ n) :
    ∃ w : ℕ, 1 ≤ w ∧ (128*w)^4 ≤ n ∧ n < (256*w)^4 := by
  have hex : ∃ w : ℕ, n < (128*(w+1))^4 := by
    refine ⟨n,(Nat.lt_succ_self n).trans_le ?_⟩
    exact (show n+1 ≤ 128*(n+1) by omega).trans (Nat.le_self_pow (by decide) _)
  let w := Nat.find hex
  have hhi : n < (128*(w+1))^4 := Nat.find_spec hex
  have hw : 1 ≤ w := by
    by_contra! h
    rw [show w = 0 by omega] at hhi
    norm_num at hhi hn
    omega
  have hlo : (128*w)^4 ≤ n := by
    have hh := Nat.find_min hex (show w-1 < w by omega)
    rw [Nat.sub_add_cancel hw] at hh
    exact le_of_not_gt hh
  exact ⟨w,hw,hlo,hhi.trans_le (Nat.pow_le_pow_left (by omega) _)⟩

theorem affine_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
      (#{e ∈ H | e.card = t} : ℝ) ≤ C * (Real.sqrt n * Real.sqrt (Real.sqrt n)) := by
  let A : ℝ := (16*128^2)^2 + 1
  have ha : 0 < A := by unfold A; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1:ℝ) < 2 by norm_num)
  obtain ⟨l,hl⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / A^2 by positivity)))
  refine ⟨2^28,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((256*l)^4),eventually_ge_atTop (128^4)] with n hn hn'
  obtain ⟨w,hw,hlo,hhi⟩ := scale n hn'
  have hle : l ≤ w := by
    by_contra! h
    exact not_le_of_gt hhi ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 256 h.le) _).trans hn)
  have he : (w:ℝ)^8/2^w < 1/A^2 := hl w hle
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at he
  obtain ⟨q,hq,hq₁,hq₂⟩ := Nat.exists_prime_lt_and_le_two_mul (8*(128*w)^2) (by positivity)
  have hq' : q ≤ 16*(128*w)^2 := by omega
  apply finite_upper hq hw hlo hhi hq₁ hq'
  have hh : (q:ℝ)^2+1 ≤ A*w^4 := by
    have hc : (q:ℝ) ≤ 16*(128*(w:ℝ))^2 := by exact_mod_cast hq'
    have h₁ : 1 ≤ (w:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hw)
    unfold A
    nlinarith only [h₁,pow_le_pow_left₀ (Nat.cast_nonneg q) hc 2]
  calc
    _ ≤ (A*w^4)^2 := pow_le_pow_left₀ (by positivity) hh 2
    _ = (w:ℝ)^8*A^2 := by ring
    _ < _ := he
end Affine


end Design734
