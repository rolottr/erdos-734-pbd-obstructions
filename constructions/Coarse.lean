import Thin

open Finset

namespace Design734

variable {p : ℝ} {w k t : ℕ}

theorem atom_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (k t : ℕ) :
    0 ≤ atom p k t :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _))

theorem atom_zero (p : ℝ) (h : k < t) : atom p k t = 0 := by
  simp [atom,Nat.choose_eq_zero_of_lt h]

theorem atom_t (p : ℝ) (k t : ℕ) :
    atom p k (t+1) * ((t+1:ℝ)*(1-p)) = atom p k t * (((k:ℝ)-t)*p) := by
  by_cases h : t < k
  · have hh : (k.choose (t+1) : ℝ) * (t+1 : ℝ) = (k.choose t : ℝ) * ((k:ℝ)-t) := by
      exact_mod_cast (show (k.choose (t+1) : ℝ) * (t+1 : ℝ) = (k.choose t : ℝ) * ((k:ℝ)-t) by
        rw [← Nat.cast_sub h.le]
        exact_mod_cast Nat.choose_succ_right_eq k t)
    unfold atom
    rw [show k - t = k - (t+1) + 1 by omega, pow_succ, pow_succ]
    linear_combination p^t * (1-p)^(k-(t+1)) * p * (1-p) * hh
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with h'|h'
    · subst k
      simp [atom_zero p (Nat.lt_succ_self _)]
    · rw [atom_zero p h',atom_zero p (by omega : k < t+1)]
      ring

theorem atom_k (p : ℝ) (k t : ℕ) :
    atom p (k+1) t * ((k+1:ℝ)-t) = atom p k t * ((k+1:ℝ)*(1-p)) := by
  by_cases h : t ≤ k
  · have hh : (k.choose t : ℝ) * (k+1 : ℝ) = ((k+1).choose t : ℝ) * ((k+1:ℝ)-t) := by
      rw [← Nat.cast_add_one,← Nat.cast_sub (show t ≤ k+1 by omega)]
      exact_mod_cast Nat.choose_mul_succ_eq k t
    unfold atom
    rw [show k+1 - t = k-t+1 by omega,pow_succ]
    linear_combination -p^t * (1-p)^(k-t) * (1-p) * hh
  · rcases Nat.eq_or_lt_of_le (show k+1 ≤ t by omega) with h'|h'
    · subst t
      simp [atom_zero p (Nat.lt_succ_self _)]
    · rw [atom_zero p h',atom_zero p (by omega : k < t)]
      ring

noncomputable def decay (w : ℕ) := 1 - 1 / (8 * (w:ℝ))

theorem decay_nn (hw : 1 ≤ w) : 0 ≤ decay w := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  unfold decay
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < 8*(w:ℝ))).mpr (by linarith))

theorem decay_le (w : ℕ) : decay w ≤ 1 := by unfold decay; simp

theorem compare_atoms {A B a b : ℝ} (hw : 1 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A*a = B*b) (ha : 32*(w:ℝ)^2 ≤ a) (hb : b ≤ a + 4*(w:ℝ)) :
    decay w * A ≤ B := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hp : (0:ℝ) < 8*w := by linarith
  have hd : decay w * (a + 4*w) ≤ a := by
    unfold decay
    field_simp
    nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < a+4*(w:ℝ) by nlinarith)
  calc
    _ = A * (decay w * (a + 4*w)) := by ring
    _ ≤ A*a := mul_le_mul_of_nonneg_left hd hA
    _ = B*b := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hB


theorem chain_up {u v : ℕ} (f : ℕ → ℝ) (hw : 1 ≤ w) (h : u ≤ v)
    (hs : ∀ i, u ≤ i → i < v → decay w * f i ≤ f (i+1)) :
    decay w ^ (v-u) * f u ≤ f v := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    rw [show v+1-u = v-u+1 by omega,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun i a b => hs i a (by omega)))
      (decay_nn hw)).trans (hs _ h (by omega))

theorem chain_down {u v : ℕ} (f : ℕ → ℝ) (hw : 1 ≤ w) (h : u ≤ v)
    (hs : ∀ i, u ≤ i → i < v → decay w * f (i+1) ≤ f i) :
    decay w ^ (v-u) * f v ≤ f u := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    rw [show v+1-u = v-u+1 by omega,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hs _ h (by omega))
      (pow_nonneg (decay_nn hw) _)).trans (ih (fun i a b => hs i a (by omega)))

theorem combine_chains {A B C : ℝ} {a b : ℕ} (hw : 1 ≤ w) (hA : 0 ≤ A)
    (h₁ : decay w ^ a * A ≤ B) (h₂ : decay w ^ b * B ≤ C) (h : a+b ≤ 4*w) :
    A ≤ 2*C := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hd : (1:ℝ)/2 ≤ decay w ^ (4*w) := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(8*w:ℝ)) by
      have := decay_nn hw; unfold decay at this; linarith) (4*w)
    unfold decay
    rw [sub_eq_add_neg]
    refine le_trans ?_ hh
    push_cast
    field_simp
    linarith
  have hd' := le_trans hd (pow_le_pow_of_le_one (decay_nn hw) (decay_le _) h)
  have hc : 1/2*A ≤ C := by
    refine (mul_le_mul_of_nonneg_right hd' hA).trans ?_
    rw [add_comm a b,pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (decay_nn hw) _)).trans h₂
  linarith

theorem up_t (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 1 ≤ w)
    (hk : 50*(w:ℝ)^2 ≤ p*(1-p)*k) (ht : (t:ℝ) ≤ k*p + 2*w) :
    decay w * atom p k t ≤ atom p k (t+1) := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  apply compare_atoms hw (atom_nonneg hp hp' _ _) (atom_nonneg hp hp' _ _) (atom_t p k t).symm
  · nlinarith only [hk, mul_le_mul_of_nonneg_left ht hp, mul_le_mul_of_nonneg_right hp'
      (Nat.cast_nonneg w),mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg w)]
  · linarith

theorem down_t (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 1 ≤ w)
    (hk : 50*(w:ℝ)^2 ≤ p*(1-p)*k) (ht : k*p ≤ (t:ℝ) + 2*w) :
    decay w * atom p k (t+1) ≤ atom p k t := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  apply compare_atoms hw (atom_nonneg hp hp' _ _) (atom_nonneg hp hp' _ _) (atom_t p k t)
  · nlinarith only [hk,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hp'),hp',
      mul_nonneg hp (Nat.cast_nonneg w),mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg w)]
  · linarith

theorem down_k (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 1 ≤ w)
    (hk : 50*(w:ℝ)^2 ≤ p*(1-p)*k) (ht : (t:ℝ) ≤ k*p + 2*w) :
    decay w * atom p (k+1) t ≤ atom p k t := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  apply compare_atoms hw (atom_nonneg hp hp' _ _) (atom_nonneg hp hp' _ _) (atom_k p k t)
  · nlinarith only [hk,ht,mul_nonneg (sq_nonneg (1-p)) (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg w)]
  · linarith

theorem up_k (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 1 ≤ w)
    (hk : 50*(w:ℝ)^2 ≤ p*(1-p)*k) (ht : k*p ≤ (t:ℝ) + 2*w) :
    decay w * atom p k t ≤ atom p (k+1) t := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  apply compare_atoms hw (atom_nonneg hp hp' _ _) (atom_nonneg hp hp' _ _) (atom_k p k t).symm
  · nlinarith only [hk,hp',mul_nonneg (sq_nonneg (1-p)) (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg w)]
  · linarith


theorem shift_atom {K s j : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 1 ≤ w)
    (hK : 64*(w:ℝ)^2 ≤ p*(1-p)*K) (hk : k ≤ K) (hk' : K ≤ k+w)
    (hj : j ≤ w) (hj' : j ≤ t) (hs : s < w) :
    atom p k (t-j) ≤ 2*(atom p (K-w-s) t + atom p (K+s) (t-w)) := by
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hpp : 0 ≤ p*(1-p) := mul_nonneg hp (sub_nonneg.mpr hp')
  have hp1 : p*(1-p) ≤ 1 := by nlinarith
  have hm (i : ℕ) (hi : K ≤ i + 2*w) : 50*(w:ℝ)^2 ≤ p*(1-p)*i := by
    have hi' : (K:ℝ) ≤ i + 2*w := by exact_mod_cast hi
    nlinarith only [hK,mul_le_mul_of_nonneg_left hi' hpp,
      mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg w),
      mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg w)]
  rcases le_total (t:ℝ) (K*p) with h|h
  · have hlim (i : ℕ) (hi : K ≤ i+2*w) : (t:ℝ) ≤ i*p+2*w := by
      have hi' : (K:ℝ) ≤ i + 2*w := by exact_mod_cast hi
      nlinarith only [h,mul_le_mul_of_nonneg_right hi' hp,
        mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg w)]
    have h1 := chain_up (u := t-j) (v := t) (atom p k) hw (by omega) (by
      intro i _ hi
      exact up_t hp hp' hw (hm k (by omega))
        (le_trans (by exact_mod_cast hi.le) (hlim k (by omega))))
    have h2 := chain_down (u := K-w-s) (v := k) (fun u => atom p u t) hw (by omega) (by
      intro i hi _
      exact down_k hp hp' hw (hm i (by omega)) (hlim i (by omega)))
    have hh := combine_chains hw (atom_nonneg hp hp' _ _) h1 h2 (by omega)
    exact le_trans hh (by linarith [atom_nonneg hp hp' (K+s) (t-w)])
  · have h1 := chain_down (u := t-w) (v := t-j) (atom p k) hw (by omega) (by
      intro i hi _
      have hti : (t:ℝ) ≤ i+w := by exact_mod_cast (show t ≤ i+w by omega)
      have hkK : (k:ℝ) ≤ K := by exact_mod_cast hk
      apply down_t hp hp' hw (hm k (by omega))
      nlinarith only [h,hti,hw',mul_le_mul_of_nonneg_right hkK hp])
    have h2 := chain_up (u := k) (v := K+s) (fun u => atom p u (t-w)) hw (by omega) (by
      intro i hi hi'
      have hiK : (i:ℝ) ≤ K+w := by exact_mod_cast (show i ≤ K+w by omega)
      have hti : (t:ℝ) ≤ ((t-w:ℕ):ℝ)+w := by exact_mod_cast (show t ≤ t-w+w by omega)
      apply up_k hp hp' hw (hm i (by omega))
      nlinarith only [h,hti,mul_le_mul_of_nonneg_right hiK hp,
        mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg w)])
    have hh := combine_chains hw (atom_nonneg hp hp' _ _) h1 h2 (by omega)
    exact le_trans hh (by linarith [atom_nonneg hp hp' (K-w-s) t])

theorem atom_pascal (p : ℝ) (k t : ℕ) :
    atom p (k+1) (t+1) = p * atom p k t + (1-p) * atom p k (t+1) := by
  rcases lt_or_ge t k with h|h
  · unfold atom
    rw [Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,
      show k-t=k-(t+1)+1 by omega,pow_succ,pow_succ]
    ring
  rcases eq_or_lt_of_le h with h|h
  · subst t
    simp [atom,pow_succ]
    ring
  rw [atom_zero p (by omega : k+1 < t+1),atom_zero p h,atom_zero p (by omega : k < t+1)]
  ring

theorem atom_sum (hp : 0 ≤ p) (hp' : p ≤ 1) (m t : ℕ) :
    p * (∑ k ∈ range m, atom p k t) ≤ 1 := by
  have hu (m : ℕ) : p * (∑ k ∈ range m, atom p k t) +
      (∑ i ∈ range (t+1), atom p m i) = 1 := by
    induction m with
    | zero =>
      rw [sum_range_succ']
      simp [atom]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ' (fun i => atom p (m+1) i)]
      simp_rw [atom_pascal p m]
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      have h0 : atom p (m+1) 0 = (1-p)*atom p m 0 := by simp [atom,pow_succ]; ring
      rw [h0]
      have hh := sum_range_succ (atom p m) t
      have hs := sum_range_succ' (atom p m) t
      linear_combination ih - p * hh - (1-p) * hs
  exact le_trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => atom_nonneg hp hp' _ _)))
    (hu m).le


section Windows

variable {V : Type} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {M : ℕ}

def Windows (H : Finset (Finset V)) (w M : ℕ) : Prop :=
  ∀ l : ℕ, #{e ∈ H | l ≤ e.card ∧ e.card < l+w} ≤ M

omit [Fintype V] [DecidableEq V] in
theorem window_sum (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : Windows H w M) (t : ℕ)
    (f : Finset V × ℕ → ℕ) (l : ℕ → ℕ) (R : ℕ)
    (hf : ∀ e ∈ H, ∀ s < w, f (e,s) < R)
    (hl : ∀ e ∈ H, ∀ s < w, l (f (e,s)) ≤ e.card ∧ e.card < l (f (e,s)) + w)
    (hi : ∀ e ∈ H, ∀ s < w, ∀ j < w, f (e,s) = f (e,j) → s = j) :
    p * (∑ e ∈ H, ∑ s ∈ range w, atom p (f (e,s)) t) ≤ M := by
  classical
  let T := H ×ˢ range w
  have hh (k : ℕ) : #{z ∈ T | f z = k} ≤ M := by
    refine le_trans ?_ (hm (l k))
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨e,s⟩ h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      obtain ⟨he,hs⟩ := mem_product.mp ha
      exact mem_filter.mpr ⟨he, hb ▸ hl e he s (mem_range.mp hs)⟩
    · rintro ⟨e,s⟩ ha ⟨e',j⟩ hb heq
      change e = e' at heq
      subst e'
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      obtain ⟨h3,h4⟩ := mem_filter.mp hb
      obtain ⟨he,hs⟩ := mem_product.mp h1
      have hj := (mem_product.mp h3).2
      exact Prod.ext rfl (hi e he _ (mem_range.mp hs) _ (mem_range.mp hj) (h2.trans h4.symm))
  have hf' : Set.MapsTo f (↑T) (↑(range R)) := by
    rintro ⟨e,s⟩ h
    obtain ⟨he,hs⟩ := mem_product.mp h
    exact mem_range.mpr (hf e he s (mem_range.mp hs))
  have hs : (∑ e ∈ H, ∑ s ∈ range w, atom p (f (e,s)) t) ≤
      M * (∑ k ∈ range R, atom p k t) := by
    rw [← sum_product (f := fun z => atom p (f z) t),← sum_fiberwise_of_maps_to hf',mul_sum]
    apply sum_le_sum
    intro k _
    rw [sum_congr rfl (g := fun _ => atom p k t)
      (fun z hz => by rw [(mem_filter.mp hz).2]),sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh k) (atom_nonneg hp hp' _ _)
  exact (mul_le_mul_of_nonneg_left hs hp).trans (by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (atom_sum hp hp' R t))

omit [DecidableEq V] in
theorem coarse_smooth (hp : 0 < p) (hp' : p ≤ 1) (hw : 1 ≤ w)
    (hK : ∀ e ∈ H, 64*(w:ℝ)^2 ≤ p*(1-p)*e.card) (hm : Windows H w M) (t : ℕ) :
    Smooth H p w (4*M/(p*w) + w) t := by
  classical
  let F (e : Finset V) := ∑ s ∈ range w, atom p (e.card-w-s) t
  let G (e : Finset V) := ∑ s ∈ range w, atom p (e.card+s) (t-w)
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hk (e : Finset V) (he : e ∈ H) : 2*w ≤ e.card := by
    have hh := hK e he
    have hu : p*(1-p) ≤ 1 := by nlinarith
    have : 2*(w:ℝ) ≤ e.card := by
      nlinarith only [hh,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg e.card),hw',
        mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg w)]
    exact_mod_cast this
  have hF : p * (∑ e ∈ H, F e) ≤ M := by
    refine window_sum hp.le hp' hm t (fun z => z.1.card-w-z.2) (fun k => k+w)
      (Fintype.card V+1) ?_ ?_ ?_
    · intro e he s hs
      have := card_le_univ e
      simp only
      omega
    · intro e he s hs
      have := hk e he
      simp only
      omega
    · intro e he s hs j hj h
      have := hk e he
      simp only at h
      omega
  have hG : p * (∑ e ∈ H, G e) ≤ M := by
    refine window_sum hp.le hp' hm (t-w) (fun z => z.1.card+z.2) (fun k => k+1-w)
      (Fintype.card V+w) ?_ ?_ ?_
    · intro e he s hs
      have := card_le_univ e
      simp only
      omega
    · intro e he s hs
      have := hk e he
      simp only
      omega
    · intro e he s hs j hj h
      simpa using h
  refine ⟨fun e => 2 * (F e + G e) / w,?_,?_,?_⟩
  · intro e _
    have hf : 0 ≤ F e := sum_nonneg (fun _ _ => atom_nonneg hp.le hp' _ _)
    have hg : 0 ≤ G e := sum_nonneg (fun _ _ => atom_nonneg hp.le hp' _ _)
    positivity
  · rw [← sum_div,← mul_sum,sum_add_distrib]
    apply add_le_add_left
    field_simp
    linarith
  · intro e he k j hu hu' hj hj'
    rw [le_div_iff₀ (by positivity : 0 < (w:ℝ))]
    have h := sum_le_sum (s := range w) (fun s hs =>
      shift_atom hp.le hp' hw (hK e he) hu hu' hj hj' (mem_range.mp hs))
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm (w:ℝ),← mul_sum,sum_add_distrib] at h
    exact h

end Windows


theorem atom_mode {n N : ℕ} (hp : 0 < p) (hp' : p < 1) (hn : (n:ℝ) = N*p)
    (t : ℕ) : atom p N t ≤ atom p N n := by
  rcases le_total t n with ht|ht
  · have hs (i : ℕ) (hi : i < n) : atom p N i ≤ atom p N (i+1) := by
      have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i+1:ℝ)*(1-p) by
        exact mul_pos (by positivity) (sub_pos.mpr hp'))
      rw [atom_t]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (atom_nonneg hp.le hp'.le _ _)
    have hchain : ∀ j, t ≤ j → j ≤ n → atom p N t ≤ atom p N j := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ h' => exact fun hj' => (h' (by omega)).trans (hs _ hj')
    exact hchain n ht le_rfl
  · induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      refine le_trans ?_ ih
      have hh : (n:ℝ) ≤ i := by exact_mod_cast h
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i+1:ℝ)*(1-p) by
        exact mul_pos (by positivity) (sub_pos.mpr hp'))
      rw [atom_t]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (atom_nonneg hp.le hp'.le _ _)

theorem atom_mode_mass {n N : ℕ} (hp : 0 < p) (hp' : p < 1) (hn : (n:ℝ) = N*p) :
    1 ≤ (N+1:ℝ)*atom p N n := by
  have hh := sum_le_sum (s := range (N+1)) (fun t _ => atom_mode hp hp' hn t)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one] at hh
  refine le_trans ?_ hh
  have h : (∑ t ∈ range (N+1), atom p N t) = (p+(1-p))^N := by
    rw [add_pow]
    apply sum_congr rfl
    intro t _
    unfold atom
    ring
  simp [h]

theorem coarse_thinning {V : Type} [DecidableEq V] [Fintype V] {H : Finset (Finset V)}
    {n M : ℕ} (hpbd : H.IsPairwiseBalancedDesign) (hsize : ∀ e ∈ H, e.card < n)
    (hp : 0 < p) (hp' : p < 1) (hn : (n:ℝ) = Fintype.card V*p) (hw : 1 ≤ w)
    (hK : ∀ e ∈ H, 64*(w:ℝ)^2 ≤ p*(1-p)*e.card) (hm : Windows H w M)
    (hexp : (Fintype.card V + (1:ℝ))^2 < 2^w) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ,
      (#{e ∈ G | e.card = t} : ℝ) ≤ 2*(4*M/(p*w)+w) := by
  apply thinning hpbd hsize hp.le hp'.le (by positivity)
    (fun t _ => coarse_smooth hp hp'.le hw hK hm t)
  have hc := atom_mode_mass hp hp' hn
  have ha := atom_nonneg hp.le hp'.le (Fintype.card V) n
  have ht := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2^w by positivity)
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ Fintype.card V + (1:ℝ) by positivity)
  linarith


open Filter

def CoarseDesigns (C : ℝ) (n : ℕ) : Prop :=
  ∃ (N w M : ℕ) (H : Finset (Finset (Fin N))),
    H.IsPairwiseBalancedDesign ∧ n < N ∧ 1 ≤ w ∧ (N+1:ℝ)^2 < 2^w ∧
    (∀ e ∈ H, e.card < n) ∧
    (∀ e ∈ H, 64*(w:ℝ)^2 ≤ ((n:ℝ)/N)*(1-(n:ℝ)/N)*e.card) ∧
    Windows H w M ∧ (N:ℝ) ≤ C*n ∧ (w:ℝ) ≤ C*Real.sqrt n ∧
    (M:ℝ) ≤ C*w*Real.sqrt n

theorem coarse_sufficient {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ n in atTop, CoarseDesigns C n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ B * Real.sqrt n := by
  refine ⟨2*(4*C^2+C),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  obtain ⟨N,w,M,H,hpbd,hN,hw,hpow,hsmall,hbig,hm,hcN,hcw,hcM⟩ := hn
  have hn' : 0 < n := hn1
  have hN' : 0 < N := by omega
  have hnN : (n:ℝ)/N < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hN)
  obtain ⟨G,hG,hg,hcnt⟩ := coarse_thinning hpbd hsmall
    (show (0:ℝ) < (n:ℝ)/N by positivity) hnN (by rw [Fintype.card_fin]; field_simp)
    hw hbig hm (by rw [Fintype.card_fin]; exact hpow)
  refine ⟨G,hG,hg,fun t => (hcnt t).trans ?_⟩
  have hbound : 4*(M:ℝ)/((n:ℝ)/N*w) ≤ 4*C^2*Real.sqrt n := by
    have hh := mul_le_mul hcM hcN (Nat.cast_nonneg N) (by positivity)
    field_simp
    nlinarith
  linarith

end Design734
