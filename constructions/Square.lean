import Design734

open Finset

namespace Design734
namespace Square

variable {X I : Type} [DecidableEq X] [Fintype X] [Fintype I] (D : I → Finset X)

noncomputable def L : (X → ℝ) →ₗ[ℝ] (I → ℝ) :=
  { toFun := fun f i => ∑ x ∈ D i, f x
    map_add' := by intro f g; ext i; simp [sum_add_distrib]
    map_smul' := by intro c f; ext i; simp [mul_sum] }

variable {m : ℕ}

noncomputable def d (m : ℕ) (x : X) : ℝ := (#{i | x ∈ D i} : ℝ) - m

theorem gram (hp : ∀ x y, x ≠ y → #{i | x ∈ D i ∧ y ∈ D i} = m)
    (f : X → ℝ) (x : X) :
    (∑ i, if x ∈ D i then L D f i else 0) = m*(∑ y, f y) + d D m x*f x := by
  let S := univ.filter (fun i => x ∈ D i)
  have he (y : X) : (∑ i ∈ S, if y ∈ D i then f y else 0) =
      m*f y + if y = x then d D m x*f x else 0 := by
    by_cases h : y = x
    · subst y
      rw [sum_congr rfl (g := fun _ => f x) (fun i hi => ite_eq_left (mem_filter.mp hi).2)]
      simp [d]
      ring
    · rw [← sum_filter,ite_eq_right h,add_zero,sum_const,nsmul_eq_mul]
      simp only [S,filter_filter,hp x y (Ne.symm h)]
  have he' (i : I) : L D f i = ∑ y, if y ∈ D i then f y else 0 := by
    rw [← sum_filter]; simp [L]
  rw [← sum_filter]
  change (∑ i ∈ S, L D f i) = _
  simp_rw [he']
  rw [sum_comm]
  simp_rw [he,sum_add_distrib,← mul_sum]
  simp

theorem injective (hp : ∀ x y, x ≠ y → #{i | x ∈ D i ∧ y ∈ D i} = m)
    (hd : ∀ x, m < #{i | x ∈ D i}) : Function.Injective (L D) := by
  have hn : ∀ (f : X → ℝ), L D f = 0 → 0 ≤ ∑ y, f y → f = 0 := by
    intro f hf hs
    have hh (x : X) : f x ≤ 0 := by
      have ha := gram D hp f x
      simp only [hf,Pi.zero_apply,ite_self,sum_const_zero] at ha
      have hb : 0 < d D m x := sub_pos.mpr (by exact_mod_cast hd x)
      exact nonpos_of_mul_nonpos_right
        (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs] : d D m x*f x ≤ 0) hb
    have hz := (sum_eq_zero_iff_of_nonpos (s := univ) (f := f) fun x _ => hh x).mp
      (le_antisymm (sum_nonpos fun x _ => hh x) hs)
    exact funext fun x => hz x (mem_univ _)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  rcases le_total 0 (∑ x, f x) with h|h
  · exact hn _ hf h
  · simpa using hn (-f) (by simp [hf]) (by simpa using h)

theorem weighted (hp : ∀ x y, x ≠ y → #{i | x ∈ D i ∧ y ∈ D i} = m)
    (f : X → ℝ) :
    (∑ i, ((D i).card- (1:ℝ))*L D f i) =
      (Fintype.card X-(1:ℝ))*(m*(∑ y, f y)) := by
  have hz := sum_congr (s₁ := univ) rfl (fun x _ => gram D hp f x)
  rw [sum_comm, sum_add_distrib (f := fun _ => (m:ℝ)*(∑ y, f y)),
    sum_const,card_univ,nsmul_eq_mul] at hz
  have hi (i : I) : (∑ x, if x ∈ D i then L D f i else 0) = (D i).card * L D f i := by
    rw [← sum_filter]; simp
  simp_rw [hi] at hz
  have hu : (∑ i, L D f i) = ∑ x, (d D m x+m)*f x := by
    have he (i : I) : L D f i = ∑ x, if x ∈ D i then f x else 0 := by
      rw [← sum_filter]; simp [L]
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    simp [d]
  simp_rw [add_mul,sum_add_distrib,← mul_sum] at hu
  simp_rw [sub_mul,one_mul,sum_sub_distrib]
  linarith



noncomputable def P (m : ℕ) (i : I) := ∑ x ∈ D i, 1 / d D m x

noncomputable def W (m : ℕ) (i j : I) := ∑ x ∈ D i ∩ D j, 1 / d D m x

theorem inverse_rows (hp : ∀ x y, x ≠ y → #{i | x ∈ D i ∧ y ∈ D i} = m)
    (hd : ∀ x, m < #{i | x ∈ D i}) (hc : Fintype.card I = Fintype.card X)
    (i j : I) [DecidableEq I] :
    (Fintype.card X-(1:ℝ))*W D m i j =
      (Fintype.card X-(1:ℝ))*(if j=i then 1 else 0) + ((D i).card-(1:ℝ))*P D m j := by
  have he : Module.finrank ℝ (X → ℝ) = Module.finrank ℝ (I → ℝ) := by simp [hc]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (injective D hp hd)
  obtain ⟨f,hf⟩ := hs (fun j => if j=i then 1 else 0)
  have hw := weighted D hp f
  simp [hf] at hw
  have ha (x : X) : (if x ∈ D i then 1 / d D m x else 0) =
      f x + (m*(∑ y, f y))*(1/d D m x) := by
    have hh := gram D hp f x
    rw [hf,← sum_filter] at hh
    simp at hh
    have hx : 0 < d D m x := sub_pos.mpr (by exact_mod_cast hd x)
    split <;> rename_i h
    · rw [ite_eq_left h] at hh
      field_simp
      linarith
    · rw [ite_eq_right h] at hh
      field_simp
      linarith
  have hj : (∑ x ∈ D j, f x) = if j=i then 1 else 0 := congrFun hf j
  have hb := sum_congr (s₁ := D j) rfl (fun x _ => ha x)
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_add_distrib,← mul_sum,hj] at hb
  unfold W P
  rw [hb,mul_add,← mul_assoc,← hw]

theorem two_sizes (hp : ∀ x y, x ≠ y → #{i | x ∈ D i ∧ y ∈ D i} = m)
    (hd : ∀ x, m < #{i | x ∈ D i}) (hc : Fintype.card I = Fintype.card X)
    (hn : 2 ≤ Fintype.card X) (i j : I) :
    (D i).card = (D j).card ∨ (D i).card + (D j).card = Fintype.card X + 1 := by
  classical
  by_cases hij : i = j
  · exact Or.inl (hij ▸ rfl)
  let n := (Fintype.card X:ℝ)
  let k := fun i => ((D i).card:ℝ)
  have hdg (i : I) : (n-k i)*P D m i = n-1 := by
    have he := inverse_rows D hp hd hc i i
    rw [show W D m i i = P D m i by simp [W,P],ite_eq_left rfl] at he
    unfold n k
    linarith
  have hsym : (k i-1)*P D m j = (k j-1)*P D m i := by
    have h₁ := inverse_rows D hp hd hc i j
    have h₂ := inverse_rows D hp hd hc j i
    rw [ite_eq_right (Ne.symm hij),
      show W D m i j = W D m j i by unfold W; rw [inter_comm]] at h₁
    rw [ite_eq_right hij] at h₂
    unfold k
    linarith
  have he : (k i-k j)*(k i+k j-(n+1))*(n-1) = 0 := by
    linear_combination -(n-k i)*(n-k j)*hsym +
      (n-k i)*(k i-1)*hdg j - (n-k j)*(k j-1)*hdg i
  have hn' : 1 < n := by unfold n; exact_mod_cast (show 1 < Fintype.card X from hn)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn'.ne')) with h|h
  · left
    exact_mod_cast sub_eq_zero.mp (show (↑(D i).card:ℝ) - ↑(D j).card = 0 from h)
  · right
    have ht := sub_eq_zero.mp h
    unfold k n at ht
    exact_mod_cast ht



theorem obstruction (hp : ∀ x y, x ≠ y → #{i | x ∈ D i ∧ y ∈ D i} = m)
    (hc : Fintype.card I = Fintype.card X) (hn : 2 ≤ Fintype.card X)
    {B : ℕ} (hB : ∀ t, #{i | (D i).card = t} ≤ B) :
    m ≤ B ∨ Fintype.card X ≤ 2*B := by
  classical
  by_cases hd : ∀ x, m < #{i | x ∈ D i}
  · right
    obtain ⟨i,_⟩ := card_pos.mp
      (show 0 < (univ : Finset I).card by rw [card_univ,hc]; omega)
    let T (k : ℕ) := univ.filter (fun j => (D j).card = k)
    have hu : univ ⊆ T (D i).card ∪ T (Fintype.card X + 1 - (D i).card) := by
      intro j _
      rcases two_sizes D hp hd hc hn j i with he|he
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    rw [← hc,← card_univ]
    exact (card_le_card hu).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (hB _) (hB _)).trans (by omega)))
  · left
    push Not at hd
    obtain ⟨x,hx⟩ := hd
    let S := univ.filter (fun i => x ∈ D i)
    have he (y : X) (hy : x ≠ y) : {i ∈ S | y ∈ D i} = S := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      exact hx.trans (by simp [S,filter_filter,hp x y hy])
    have hh : S ⊆ univ.filter (fun i => (D i).card = Fintype.card X) := by
      intro i hi
      have hu : D i = univ := eq_univ_of_forall (fun y => by
        by_cases hy : x = y
        · rw [← hy]; exact (mem_filter.mp hi).2
        · exact (mem_filter.mp (show i ∈ S.filter (fun j => y ∈ D j)
            by rw [he y hy]; exact hi)).2)
      exact mem_filter.mpr ⟨mem_univ _,by rw [hu,card_univ]⟩
    obtain ⟨y,hy⟩ : ∃ y : X, x ≠ y := by
      by_contra! h
      have hu : univ ⊆ ({x} : Finset X) := fun y _ => mem_singleton.mpr (h y).symm
      have := card_le_card hu
      simp only [card_univ,card_singleton] at this
      omega
    have hc' : S.card = m := by
      have := congrArg Finset.card (he y hy)
      simpa only [S,filter_filter,hp x y hy] using this.symm
    rw [← hc']
    exact (card_le_card hh).trans (hB _)

end Square

end Design734
