import Design734

open Finset

namespace Design734

variable {V I : Type} [DecidableEq V] [Fintype V] {H : Finset (Finset V)}

theorem degree_two (hp : H.IsPairwiseBalancedDesign) (hproper : ∀ e ∈ H, e.card < Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (x : V) : 2 ≤ #{e ∈ H | x ∈ e} := by
  obtain ⟨y,hy⟩ : ∃ y : V, y ≠ x := by
    by_contra! h
    have hu : (univ : Finset V) ⊆ {x} := fun a _ => mem_singleton.mpr (h a)
    have := card_le_card hu
    simp only [card_univ,card_singleton] at this
    omega
  obtain ⟨e,⟨he,hx,_⟩,_⟩ := (pbd_iff H).mp hp |>.2 x y (Ne.symm hy)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ e := by
    by_contra! h
    have := card_le_card (show univ ⊆ e from fun z _ => h z)
    rw [card_univ] at this
    exact (hproper _ he).not_ge this
  obtain ⟨f,⟨hf,hfx,hfz⟩,_⟩ := (pbd_iff H).mp hp |>.2 x z (by rintro rfl; contradiction)
  exact one_lt_card.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩,f,mem_filter.mpr ⟨hf,hfx⟩,
    by rintro rfl; contradiction⟩

theorem fisher (hp : H.IsPairwiseBalancedDesign) (hproper : ∀ e ∈ H, e.card < Fintype.card V)
    (hn : 2 ≤ Fintype.card V) : Fintype.card V ≤ H.card := by
  let L : (V → ℝ) →ₗ[ℝ] (↥H → ℝ) :=
    { toFun := fun f e => ∑ x ∈ e.val, f x
      map_add' := by intro f g; ext e; simp [sum_add_distrib]
      map_smul' := by intro c f; ext e; simp [mul_sum] }
  have hz : ∀ f, L f = 0 → ∀ x : V,
      (∑ y, f y) + ((#{e ∈ H | x ∈ e} : ℝ)-1) * f x = 0 := by
    intro f hf x
    let A := H.filter (fun e => x ∈ e)
    have hsum : (∑ e ∈ A, ∑ y ∈ e, f y) = 0 :=
      sum_eq_zero fun e he => congrFun hf ⟨e,(mem_filter.mp he).1⟩
    have hcodeg (y : V) : (∑ e ∈ A, if y ∈ e then f y else 0) =
        f y + if y = x then ((A.card : ℝ)-1)*f x else 0 := by
      by_cases hy : y = x
      · subst y
        rw [sum_congr rfl (g := fun _ => f x) (fun e he => ite_eq_left (mem_filter.mp he).2)]
        simp
        ring
      · obtain ⟨b,⟨hb,hx,hby⟩,hu⟩ := (pbd_iff H).mp hp |>.2 x y (Ne.symm hy)
        rw [ite_eq_right hy, add_zero, sum_eq_single_of_mem b (mem_filter.mpr ⟨hb,hx⟩), ite_eq_left hby]
        intro e he hne
        exact ite_eq_right fun hey => hne (hu e ⟨(mem_filter.mp he).1,(mem_filter.mp he).2,hey⟩)
    have hpw (e : Finset V) : ∑ y ∈ e, f y = ∑ y : V, if y ∈ e then f y else 0 := by
      rw [← sum_filter]
      simp
    simp_rw [hpw] at hsum
    rw [sum_comm] at hsum
    simp_rw [hcodeg,sum_add_distrib] at hsum
    simpa [A] using hsum
  have neg : ∀ f, L f = 0 → 0 ≤ ∑ y, f y → f = 0 := by
    intro f hf hs
    have hfx (x : V) : f x ≤ 0 := by
      have hd : (2 : ℝ) ≤ #{e ∈ H | x ∈ e} := by exact_mod_cast degree_two hp hproper hn x
      nlinarith [hz f hf x]
    have hzero := (sum_eq_zero_iff_of_nonpos (s := univ) (f := f) fun x _ => hfx x).mp
      (le_antisymm (sum_nonpos (fun x _ => hfx x)) hs)
    exact funext fun x => hzero x (mem_univ _)
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    rcases le_total 0 (∑ y, f y) with h|h
    · exact neg _ hf h
    · simpa using neg (-f) (by simp [hf]) (by simpa using h)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj


variable (A : Finset I) (B : I → Finset V) {r : ℕ}

theorem variance_indexed (hr : 0 < r)
    (hdeg : ∀ x : V, #{i ∈ A | x ∈ B i} = r)
    (hpair : ∀ x y : V, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    (hA : A.card ≤ r*r) :
    (∑ i ∈ A, (((B i).card : ℝ) - Fintype.card V / (r : ℝ))^2) ≤ (Fintype.card V : ℝ)*r := by
  classical
  let n : ℝ := Fintype.card V
  have hrs : (0 : ℝ) < r := by exact_mod_cast hr
  have hcnt (x : V) : (∑ i ∈ A, if x ∈ B i then (1:ℝ) else 0) = r := by
    rw [← sum_filter]
    simp [hdeg]
  have hi (i : I) : ((B i).card : ℝ) = ∑ x : V, if x ∈ B i then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp
  have hsum : (∑ i ∈ A, ((B i).card : ℝ)) = n*r := by
    simp_rw [hi]
    rw [sum_comm]
    simp [hcnt,n]
  have hmass (x y : V) :
      (∑ i ∈ A, if x ∈ B i then (if y ∈ B i then (1:ℝ) else 0) else 0)
      ≤ 1 + if y = x then (r:ℝ) else 0 := by
    by_cases h : y = x
    · subst y
      simp only [ite_true]
      simp_rw [← ite_and, and_self]
      rw [hcnt]
      linarith
    simp_rw [← ite_and, ← sum_filter]
    simp only [h, ite_false, add_zero, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hpair x y (Ne.symm h)
  have hdeg2 (x : V) :
      (∑ i ∈ A, if x ∈ B i then ((B i).card : ℝ) else 0) ≤ n + r := by
    simp_rw [hi, ite_sum_zero]
    rw [sum_comm]
    exact (sum_le_sum (fun y _ => hmass x y)).trans (by simp [sum_add_distrib,n])
  have hs2 : (∑ i ∈ A, ((B i).card : ℝ)^2) ≤ n * (n + r) := by
    have hex (i : I) : ((B i).card : ℝ)^2 =
        ∑ x : V, if x ∈ B i then ((B i).card : ℝ) else 0 := by
      rw [← sum_filter]; simp [sq]
    simp_rw [hex]
    rw [sum_comm]
    exact (sum_le_sum (fun x _ => hdeg2 x)).trans (by simp [n,mul_add])
  have hc : (A.card : ℝ) * (n / r)^2 ≤ n^2 := by
    calc
      _ ≤ ((r : ℝ)*r) * (n / r)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (sq_nonneg _)
      _ = _ := by field_simp
  have he (k : ℝ) : (k - n/r)^2 = k^2 - (2*(n/r))*k + (n/r)^2 := by ring
  change (∑ i ∈ A, (((B i).card : ℝ) - n/r)^2) ≤ n*r
  simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hsum,sum_const,nsmul_eq_mul]
  have hid : 2*(n/r)*(n*r) = 2*n^2 := by field_simp
  nlinarith


theorem variance_bound (ha : H ⊆ A.image B) (hr : 0 < r)
    (hdeg : ∀ x : V, #{i ∈ A | x ∈ B i} = r)
    (hpair : ∀ x y : V, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    (hA : A.card ≤ r*r) :
    (∑ e ∈ H, ((e.card : ℝ) - Fintype.card V / (r : ℝ))^2) ≤ (Fintype.card V : ℝ)*r := by
  classical
  refine (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => sq_nonneg _)).trans ?_
  exact variance_indexed A B hr hdeg hpair hA

omit [DecidableEq V] [Fintype V] in
theorem window_bound {s : Finset (Finset V)} (hs : s ⊆ H) {μ : ℝ} {w M : ℕ}
    (hw : ∀ e ∈ s, |(e.card : ℝ) - μ| ≤ w)
    (hm : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M) :
    s.card ≤ (2*w+1)*M := by
  let T := s.image card
  by_cases ht : T.Nonempty
  · have hs' (t : ℕ) (h : t ∈ T) : |(t:ℝ) - μ| ≤ w := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact hw e he
    have hu := abs_le.mp (hs' _ (T.max'_mem ht))
    have hl := abs_le.mp (hs' _ (T.min'_mem ht))
    have hd : T.max' ht ≤ T.min' ht + 2*w := by
      exact_mod_cast (show (T.max' ht : ℝ) ≤ (T.min' ht : ℝ) + 2*w by linarith)
    have ht' : T.card ≤ 2*w+1 := by
      have hsub : T ⊆ Icc (T.min' ht) (T.max' ht) :=
        fun t h => mem_Icc.mpr ⟨T.min'_le t h,T.le_max' t h⟩
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    calc
      s.card = ∑ t ∈ T, #{e ∈ s | e.card = t} :=
        card_eq_sum_card_fiberwise (fun e he => mem_image_of_mem card he)
      _ ≤ ∑ _ ∈ T, M := sum_le_sum fun t _ => (card_le_card (filter_subset_filter _ hs)).trans (hm t)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right M ht'
  · have he : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      exact ht ⟨_,mem_image_of_mem card he⟩
    simp [he]

theorem spread_obstruction (hp : H.IsPairwiseBalancedDesign)
    (hproper : ∀ e ∈ H, e.card < Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (ha : H ⊆ A.image B) (hr : 0 < r)
    (hdeg : ∀ x : V, #{i ∈ A | x ∈ B i} = r)
    (hpair : ∀ x y : V, x ≠ y → #{i ∈ A | x ∈ B i ∧ y ∈ B i} ≤ 1)
    (hA : A.card ≤ r*r) {w M : ℕ} (hw : 2*r ≤ w^2)
    (hm : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M) :
    Fintype.card V ≤ 2 * ((2*w+1)*M) := by
  classical
  let μ : ℝ := Fintype.card V / (r:ℝ)
  let s := H.filter (fun e => |(e.card:ℝ)-μ| ≤ w)
  have gs : s ⊆ H := filter_subset _ _
  have small := window_bound gs (μ := μ) (w := w) (fun _ h => (mem_filter.mp h).2) hm
  let bad := H \ s
  have large : (bad.card : ℝ) * (2*r) ≤ (Fintype.card V : ℝ)*r := by
    calc
      _ = ∑ _ ∈ bad, 2*(r:ℝ) := by simp
      _ ≤ ∑ e ∈ bad, ((e.card : ℝ) - μ)^2 := by
        apply sum_le_sum
        intro e he
        have hbad : (w:ℝ) < |(e.card:ℝ)-μ| :=
          lt_of_not_ge (fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩))
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg w) hbad.le 2
        rw [sq_abs] at hsq
        exact le_trans (by exact_mod_cast hw) hsq
      _ ≤ ∑ e ∈ H, ((e.card : ℝ) - μ)^2 :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := variance_bound A B ha hr hdeg hpair hA
  have hbad : 2 * bad.card ≤ Fintype.card V := by
    have h : (2:ℝ)*bad.card ≤ Fintype.card V :=
      le_of_mul_le_mul_right (by nlinarith) (show (0:ℝ) < r by exact_mod_cast hr)
    exact_mod_cast h
  have hcard : bad.card + s.card = H.card := card_sdiff_add_card_eq_card gs
  have := fisher hp hproper hn
  omega

end Design734
