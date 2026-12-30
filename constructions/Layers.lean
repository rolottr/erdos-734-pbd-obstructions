import Design734

open Finset

namespace Design734
namespace Layers

variable {X Y : Type} [DecidableEq X] [AddCommGroup Y] {D E : Y → Finset X} {v : X → Y}

def Covers (D E : Y → Finset X) (v : X → Y) : Prop :=
  ∀ (b : Y) (x y : X), x ≠ y →
    (x ∈ D b ∧ y ∈ D b ↔ ¬ (x ∈ E (b-v x-v y) ∧ y ∈ E (b-v x-v y)))

theorem tournament {T : Finset X} (f : X → X)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x = y ∨ f y = x) : T.card ≤ 3 := by
  by_contra! hT
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have hc : 1 < (T.erase x |>.erase (f x)).card := by
    rw [card_erase_eq_ite,card_erase_of_mem hx]
    split <;> omega
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp hc
  obtain ⟨hyf,hy⟩ := mem_erase.mp hy
  obtain ⟨hzf,hz⟩ := mem_erase.mp hz
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have ha := (h x hx y hy hyx.symm).resolve_left hyf.symm
  have hb := (h x hx z hz hzx.symm).resolve_left hzf.symm
  rcases h y hy z hz hyz with he|he
  · exact hzx (he.symm.trans ha)
  · exact hyx (he.symm.trans hb)

def full (D : Y → Finset X) (v : X → Y) (t : Y) : Prop :=
  ∀ x, x ∈ D (t+v x)

open scoped Classical in
noncomputable def exceptional (D : Y → Finset X) (v : X → Y) (b : Y) :=
  (D b).filter (fun x => ¬full D v (b-v x))

open scoped Classical in
noncomputable def opposite (D E : Y → Finset X) (v : X → Y) (b : Y) :=
  (E b).filter (fun x => full D v (b+v x))

theorem exceptional_le (h : Covers D E v) (b : Y) :
    (exceptional D v b).card ≤ 3 := by
  classical
  · have hh (x : X) : ∃ z, x ∈ exceptional D v b → z ∉ D (b-v x+v z) := by
      by_cases he : x ∈ exceptional D v b
      · have ht := (mem_filter.mp he).2
        unfold full at ht
        push Not at ht
        obtain ⟨z,hz⟩ := ht
        exact ⟨z,fun _ => hz⟩
      · exact ⟨x,fun h => False.elim (he h)⟩
    choose f hf using hh
    apply tournament f
    intro x hx y hy hxy
    by_contra! hbad
    have ha := ((h (b-v x+v (f x)) (f x) y hbad.1).not.mp
      (fun he => hf x hx he.1))
    have hb := ((h (b-v y+v (f y)) (f y) x hbad.2).not.mp
      (fun he => hf y hy he.1))
    rw [not_not,show b-v x+v (f x)-v (f x)-v y = b-v x-v y by abel] at ha
    rw [not_not,show b-v y+v (f y)-v (f y)-v x = b-v x-v y by abel] at hb
    exact (h b x y hxy).mp ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩ ⟨hb.2,ha.2⟩

theorem opposite_le (h : Covers D E v) (b : Y) :
    (opposite D E v b).card ≤ 1 := by
  classical
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  by_contra hxy
  have hf := (h (b+v x+v y) x y hxy).mp
    ⟨by rw [add_right_comm]; exact hy' x,hx' y⟩
  rw [show b+v x+v y-v x-v y = b by abel] at hf
  exact hf ⟨hx,hy⟩

variable [Fintype X] [Fintype Y]

theorem incidence (h : Covers D E v) :
    (∑ b, (D b).card) + (∑ b, (E b).card) ≤
      Fintype.card Y * (Fintype.card X + 4) := by
  classical
  let R (b : Y) := exceptional D v b
  let S (b : Y) := opposite D E v b
  have hc (x : X) (b : Y) :
      (if x ∈ D b then 1 else 0) + (if x ∈ E (b-(v x+v x)) then 1 else 0) ≤
      1 + (if x ∈ R b then 1 else 0) + (if x ∈ S (b-(v x+v x)) then 1 else 0) := by
    by_cases hd : x ∈ D b <;> by_cases he : x ∈ E (b-(v x+v x))
    · by_cases hf : full D v (b-v x)
      · have hs : x ∈ S (b-(v x+v x)) := mem_filter.mpr ⟨he,by
          rw [show b-(v x+v x)+v x = b-v x by abel]; exact hf⟩
        rw [ite_eq_left hs]
        split_ifs <;> omega
      · have hr : x ∈ R b := mem_filter.mpr ⟨hd,hf⟩
        rw [ite_eq_left hr]
        split_ifs <;> omega
    all_goals split_ifs <;> omega
  have hs (x : X) := sum_le_sum (s := univ) (fun b _ => hc x b)
  have hsub (x : X) (f : Y → Finset X) :
      (∑ b, if x ∈ f (b-(v x+v x)) then 1 else 0) = ∑ b, if x ∈ f b then 1 else 0 :=
    Equiv.sum_comp (Equiv.subRight (v x+v x)) (fun b => if x ∈ f b then 1 else 0)
  simp_rw [sum_add_distrib,hsub] at hs
  have hu := sum_le_sum (s := univ) (fun x _ => hs x)
  have hu' (f : Y → Finset X) :
      (∑ x, ∑ b, if x ∈ f b then 1 else 0) = ∑ b, (f b).card := by
    rw [sum_comm]
    simp
  simp_rw [sum_add_distrib,hu'] at hu
  have hr := sum_le_sum (s := univ) (fun b _ => exceptional_le h b)
  have hs' := sum_le_sum (s := univ) (fun b _ => opposite_le h b)
  dsimp [R,S] at hu
  simp only [sum_const,card_univ,smul_eq_mul] at hu hr hs'
  nlinarith



def pair (T : Finset X) (x y : X) : ℕ := if x ∈ T ∧ y ∈ T then 1 else 0

theorem pair_sum (T : Finset X) :
    (∑ x, ∑ y ∈ univ.erase x, pair T x y) = T.card*(T.card-1) := by
  have hh (x : X) :
      (∑ y ∈ univ.erase x, pair T x y) = if x ∈ T then T.card-1 else 0 := by
    by_cases h : x ∈ T
    · simp only [pair,h,true_and,ite_true,← sum_filter,sum_const,smul_eq_mul,mul_one]
      have he : {y ∈ univ.erase x | y ∈ T} = T.erase x := by ext; simp
      rw [he,card_erase_of_mem h]
    · simp [pair,h]
  simp_rw [hh]
  rw [← sum_filter]
  simp

theorem pairs (h : Covers D E v) :
    (∑ b, (D b).card*((D b).card-1)) + (∑ b, (E b).card*((E b).card-1)) =
      Fintype.card Y * Fintype.card X * (Fintype.card X-1) := by
  have hh (x y : X) (hxy : x ≠ y) :
      (∑ b, pair (D b) x y) + (∑ b, pair (E b) x y) = Fintype.card Y := by
    have hu := Equiv.sum_comp ((Equiv.subRight (v x)).trans (Equiv.subRight (v y)))
      (fun b => pair (E b) x y)
    rw [← hu,← sum_add_distrib]
    trans ∑ _ : Y, 1
    · apply sum_congr rfl
      intro b _
      change pair (D b) x y + pair (E (b-v x-v y)) x y = 1
      unfold pair
      have ht := h b x y hxy
      split_ifs <;> first | decide | tauto
    · simp
  have he (f : Y → Finset X) :
      (∑ b, (f b).card*((f b).card-1)) =
      ∑ x, ∑ y ∈ univ.erase x, ∑ b, pair (f b) x y := by
    simp_rw [← pair_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,he,← sum_add_distrib]
  trans ∑ _ : X, ((Fintype.card X-1)*Fintype.card Y)
  · apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib,sum_congr rfl (g := fun _ => Fintype.card Y)
      (fun y hy => hh x y (mem_erase.mp hy).1.symm),sum_const,card_erase_of_mem (mem_univ _),
      card_univ,smul_eq_mul]
  · rw [sum_const,card_univ,smul_eq_mul]; ring

omit [DecidableEq X] [AddCommGroup Y] in
theorem high_rows {B : ℕ} (hm : 9 ≤ Fintype.card X) (f : Y → Finset X)
    (hB : ∀ t, #{b | (f b).card = t} ≤ B) :
    (∑ b, (f b).card*((f b).card-1)) ≤
      (Fintype.card X-9)*(∑ b, (f b).card) + 8*Fintype.card X*(8*B) := by
  classical
  let m := Fintype.card X
  let A := univ.filter (fun b => m ≤ (f b).card+7)
  have hc : A.card ≤ 8*B := by
    have ht : Set.MapsTo (fun b => (f b).card) (↑A) (↑(Icc (m-7) m)) := by
      intro b hb
      exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (mem_filter.mp hb).2,card_le_univ _⟩
    rw [card_eq_sum_card_fiberwise ht]
    apply le_trans (b := ∑ _ ∈ Icc (m-7) m, B)
    · apply sum_le_sum
      intro t _
      exact le_trans (card_le_card (filter_subset_filter _ (subset_univ A))) (hB t)
    · have hh : 9 ≤ m := hm
      rw [sum_const,smul_eq_mul,Nat.card_Icc,show m+1-(m-7) = 8 by omega]
  have hi (b : Y) : (f b).card*((f b).card-1) ≤
      (m-9)*(f b).card + if b ∈ A then 8*m else 0 := by
    have hh : 9 ≤ m := hm
    have hk : (f b).card ≤ m := card_le_univ _
    split
    · calc
        _ ≤ (f b).card*((m-9)+8) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by nlinarith
    next h =>
      have : ¬ m ≤ (f b).card+7 := fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
      rw [add_zero,mul_comm (m-9)]
      exact Nat.mul_le_mul_left _ (by omega)
  have hs := sum_le_sum (s := univ) (fun b _ => hi b)
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,filter_mem_eq_inter,univ_inter,
    smul_eq_mul,mul_comm A.card] at hs
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)

theorem obstruction (h : Covers D E v) (hm : 9 ≤ Fintype.card X) {B : ℕ}
    (hd : ∀ t, #{b | (D b).card = t} ≤ B) (he : ∀ t, #{b | (E b).card = t} ≤ B) :
    Fintype.card Y ≤ 32*B := by
  classical
  have h₁ := Nat.add_le_add (high_rows hm D hd) (high_rows hm E he)
  rw [pairs h] at h₁
  have h₂ := Nat.mul_le_mul_left (Fintype.card X - 9) (incidence h)
  have h₃ : Fintype.card X-1 = (Fintype.card X-9)+8 := by omega
  rw [h₃] at h₁
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*Fintype.card X by omega)
  nlinarith [Nat.mul_le_mul_left (Fintype.card Y) (Nat.sub_le (Fintype.card X) 9)]



section Polynomial

variable {K : Type} [Field K] [Fintype K]

def domains (A B : K → Finset X) (i : Bool × K) := if i.1 then B i.2 else A i.2

def heights (f : X → K) (i : Bool × K) (x : X) :=
  i.2 * f x + if i.1 then (f x)^2 else 0

omit [Fintype X] in
theorem of_quadratic {A B : K → Finset X} {f : X → K} (hf : Function.Injective f)
    (h : diffCover univ (domains A B) (heights f)) : Covers A B f := by
  intro b x y hxy
  let c := b-f x-f y
  let z := b*(f x-f y)
  have he : heights f (false,b) x - heights f (false,b) y = z := by
    simp [heights,z,mul_sub]
  have he' : heights f (true,c) x - heights f (true,c) y = z := by
    simp only [heights,ite_true,c,z]
    ring
  have hh := h x y hxy z
  constructor
  · intro hd hb
    have hu : (false,b) = (true,c) := hh.unique ⟨mem_univ _,hd.1,hd.2,he⟩
      ⟨mem_univ _,hb.1,hb.2,he'⟩
    exact Bool.false_ne_true (congrArg Prod.fst hu)
  · intro hnot
    obtain ⟨⟨a,u⟩,⟨_,hx,hy,hu⟩,_⟩ := hh
    have hn : f x - f y ≠ 0 := sub_ne_zero.mpr (hf.ne hxy)
    cases a
    · have heq : u = b := by
        apply mul_right_cancel₀ hn
        simpa [heights,mul_sub,z] using hu
      subst u
      exact ⟨hx,hy⟩
    · have heq : u = c := by
        apply mul_right_cancel₀ hn
        simp only [heights,ite_true,z] at hu
        unfold c
        linear_combination hu
      subst u
      exact False.elim (hnot ⟨hx,hy⟩)

theorem quadratic_obstruction {A B : K → Finset X} {f : X → K} (hf : Function.Injective f)
    (h : diffCover univ (domains A B) (heights f))
    (hm : 9 ≤ Fintype.card X) {M : ℕ}
    (hd : ∀ t, #{b | (A b).card = t} ≤ M) (he : ∀ t, #{b | (B b).card = t} ≤ M) :
    Fintype.card K ≤ 32*M :=
  obstruction (of_quadratic hf h) hm hd he

end Polynomial
end Layers


end Design734
