import Linear

open Finset

namespace Design734
namespace Linear

variable {X I Y K : Type} [DecidableEq X] [Fintype X] [Fintype Y] [AddCommGroup Y]

theorem square_sum {R : Finset I} {D : I → Finset X} {h : I → X → Y}
    (hd : diffCover R D h) :
    (∑ i ∈ R, (D i).card^2) ≤ Fintype.card Y * (Fintype.card X)^2 +
      R.card*Fintype.card X := by
  classical
  have hc (x y : X) : #{i ∈ R | x ∈ D i ∧ y ∈ D i} ≤
      Fintype.card Y + if y = x then R.card else 0 := by
    split
    · exact le_add_left (card_filter_le _ _)
    next hxy =>
      rw [add_zero,← card_univ]
      apply card_le_card_of_injOn (fun i => h i x - h i y)
      · exact fun _ _ => mem_univ _
      · intro i hi j hj he
        obtain ⟨hi,hx,hy⟩ := mem_filter.mp hi
        obtain ⟨hj,hx',hy'⟩ := mem_filter.mp hj
        exact (hd x y (Ne.symm hxy) _).unique ⟨hi,hx,hy,rfl⟩ ⟨hj,hx',hy',he.symm⟩
  have he (i : I) : (D i).card^2 =
      ∑ x : X, ∑ y : X, if x ∈ D i ∧ y ∈ D i then 1 else 0 := by
    have hh (x : X) : (∑ y : X, if x ∈ D i ∧ y ∈ D i then 1 else 0) =
        if x ∈ D i then (D i).card else 0 := by
      by_cases hx : x ∈ D i <;> simp [hx]
    simp_rw [hh]
    rw [← sum_filter]
    simp [sq]
  have hh : (∑ i ∈ R, (D i).card^2) =
      ∑ x : X, ∑ y : X, #{i ∈ R | x ∈ D i ∧ y ∈ D i} := by
    simp_rw [he,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hh]
  refine le_trans (sum_le_sum (fun x _ => sum_le_sum (fun y _ => hc x y))) ?_
  simp [sum_add_distrib]
  nlinarith

theorem flag_algebra {q f k : ℕ} (hq : 2 ≤ q) (h : f*(q*q-k) ≤ (q+1)^3)
    (hf : f ≤ (q+1)*q) :
    2*(q*q)*f ≤ 32*q^3 + k^2 + if q*q < k+64*q then 4*q^4 else 0 := by
  have ht : (q+1)^3 ≤ 8*q^3 := by
    calc
      _ ≤ (2*q)^3 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  split
  · have hh := Nat.mul_le_mul_left (2*(q*q)) (hf.trans (show (q+1)*q ≤ (2*q)*q from
      Nat.mul_le_mul_right q (by omega)))
    nlinarith only [hh,Nat.zero_le (32*q^3 + k^2)]
  next hu =>
    have hh := h.trans ht
    by_cases hk : 2*k ≤ q*q
    · have h₁ := Nat.mul_le_mul_left f (show q*q ≤ 2*(q*q-k) by omega)
      nlinarith only [h₁,hh,Nat.zero_le (k^2)]
    · have h₁ := Nat.mul_le_mul_left f (show 64*q ≤ q*q-k by omega)
      have h₂ := Nat.pow_le_pow_left (le_of_not_ge hk) 2
      have h₃ : 8*f ≤ q*q := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*q by positivity)
        nlinarith only [h₁,hh]
      nlinarith only [h₂,Nat.mul_le_mul_left (q*q) h₃,Nat.zero_le (32*q^3)]

theorem rigid_algebra {q N R F B : ℕ} (hq : 2 ≤ q)
    (hl : (q+1)*q*(N*q) ≤ (q+1)*q*R + q*F)
    (hu : 2*(q*q)*F ≤ R*(32*q^3) + (N*(q*q)^2 + R*(q*q)) + B*(4*q^4)) :
    q*N ≤ 37*R + 4*q*B := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^3 by positivity)
  have he := Nat.mul_le_mul_left (2*q) hl
  have hh := Nat.mul_le_mul_left (3*q^2*R) (show 1 ≤ q by omega)
  nlinarith only [he,hu,hh,Nat.zero_le (2*q^3*N)]

variable [Field K] [Fintype K] [DecidableEq K] [Module K Y]

theorem rigidity (R : Finset I) (D : I → Finset (K × K))
    (h : I → (K × K) →ₗ[K] Y) (c : I → Y)
    (hd : diffCover R D (fun i x => h i x + c i)) :
    Fintype.card K * Fintype.card Y ≤ 37*R.card +
      4*Fintype.card K*#{i ∈ R | Fintype.card K * Fintype.card K < (D i).card + 64*Fintype.card K} := by
  classical
  let q := Fintype.card K
  let A := (univ : Finset (Option K × K))
  let f (i : I) := #{j ∈ A | line j ⊆ D i}
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hn : A.card = (q+1)*q := by simp [A,q]
  have ha : A.card ≤ (q+1)*(q+1) := by rw [hn]; gcongr; omega
  have hj (j : Option K × K) (_ : j ∈ A) :
      Fintype.card Y*q ≤ R.card + q*#{i ∈ R | line j ⊆ D i} := by
    change Fintype.card Y*Fintype.card K ≤ R.card + Fintype.card K*_
    rw [← line_card j]
    apply slope_mass _ (by rw [line_card]; exact hq) R D (fun i => h i (dir j.1))
    intro x hx y hy hxy z
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    have hu : u-v ≠ 0 := sub_ne_zero.mpr (fun he => hxy (congrArg (pos j) he))
    have hh := hd _ _ hxy ((u-v) • z)
    simp only [add_sub_add_right_eq_sub,← map_sub,pos_sub,map_smul,
      (smul_right_injective Y hu).eq_iff] at hh
    exact hh
  have hs := sum_le_sum hj
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,← mul_sum,hn] at hs
  have he : (∑ j ∈ A, #{i ∈ R | line j ⊆ D i}) = ∑ i ∈ R, f i := by
    dsimp [f]
    simp_rw [card_filter]
    rw [sum_comm]
  rw [he] at hs
  apply rigid_algebra hq hs
  have hb (i : I) (hi : i ∈ R) :
      2*(q*q)*f i ≤ 32*q^3 + (D i).card^2 +
        if q*q < (D i).card + 64*q then 4*q^4 else 0 := by
    have hc := full_mass A line (r := q+1) (by omega) line_degree line_codegree ha (D i)
    rw [Fintype.card_prod] at hc
    exact flag_algebra hq hc ((card_filter_le _ _).trans hn.le)
  have hh := sum_le_sum hb
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at hh
  have ht := square_sum hd
  rw [Fintype.card_prod] at ht
  exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_left ht _) _)

theorem sharp_obstruction (R : Finset I) (D : I → Finset (K × K))
    (h : I → (K × K) →ₗ[K] Y) (c : I → Y)
    (hd : diffCover R D (fun i x => h i x + c i)) {M : ℕ}
    (hm : ∀ t, #{i ∈ R | (D i).card = t} ≤ M) :
    Fintype.card Y ≤ 330*M*Fintype.card K := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hr : R.card ≤ M*(q*q+1) := by
    have hu := window_mass R D hm (Fintype.card (K × K) + 1)
    have hh : {i ∈ R | Fintype.card (K × K) < (D i).card + (Fintype.card (K × K)+1)} = R := by
      exact filter_true_of_mem (by intro i _; omega)
    rw [hh,Fintype.card_prod,mul_comm _ M] at hu
    exact hu
  have ht := window_mass R D hm (64*q)
  rw [Fintype.card_prod] at ht
  have h1 := rigidity R D h c hd
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
  change q * Fintype.card Y ≤ q*(330*M*q)
  change q * Fintype.card Y ≤ 37*R.card +
    4*q*#{i ∈ R | q*q < (D i).card + 64*q} at h1
  have h2 := Nat.mul_le_mul_left (4*q) ht
  change 4*q*#{i ∈ R | q*q < (D i).card + 64*q} ≤ 4*q*(64*q*M) at h2
  nlinarith only [h1,h2,hr,Nat.mul_le_mul_left M (show 1 ≤ q*q by nlinarith)]

end Linear


end Design734
