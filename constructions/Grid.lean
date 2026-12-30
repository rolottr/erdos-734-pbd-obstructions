import Walks
import Pivots

open Finset
open scoped Pointwise

namespace Design734
namespace Grid

variable {F : Type} [Field F] [DecidableEq F]

def points (A B : Finset F) (E : F → F → Prop) [DecidableRel E] :=
  {p ∈ A ×ˢ B | E p.1 p.2}

def cell (S : Finset (F × F)) (D : Finset F) (r t x : F) :=
  S.filter fun p => (p.1-t)/r ∈ D ∧ (p.2-x)/r ∈ D

variable {A B W D : Finset F} {E : F → F → Prop} [DecidableRel E]

omit [Field F] [DecidableEq F] in
theorem lower {l : ℕ} (h : ∀ b ∈ W, l ≤ #{a ∈ A | E a b}) :
    W.card*l ≤ (points A W E).card := by
  have he (b : F) : #{a ∈ A | E a b} = ∑ a ∈ A, if E a b then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hh := sum_le_sum h
  simp_rw [he] at hh
  rw [sum_comm (s := W),← sum_product',← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one] at hh
  exact hh

theorem grid_energy (ha : A.Nonempty) (hw : W ⊆ B)
    {r x : F} (hline : ∀ b ∈ W, (b-x)/r ∈ D)
    (hd : ∀ a ∈ D, ∀ b ∈ D, a-b ∈ D) (E : F → F → Prop) [DecidableRel E] :
    ∃ t ∈ A, (points A W E).card^2 ≤
      (Walks.projection A B E 1).card * A.card * (cell (points A B E) D r t x).card := by
  let S := points A W E
  let T := points A B E
  let f (z : F × F) := z.1+z.2
  let C := {p ∈ S ×ˢ S | f p.1 = f p.2}
  let g (p : (F × F) × (F × F)) := p.2.1
  let m (t : F) := (cell T D r t x).card
  obtain ⟨t,ht,hmax⟩ := exists_max_image A m ha
  have hf (p) (hp : p ∈ S) : f p ∈ Walks.projection A B E 1 := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    simpa [f] using Walks.mem_projection A B E 1 h₁ (hw h₂) he
  have hg (p) (hp : p ∈ C) : g p ∈ A :=
    (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).2).1).1
  have he : C.card ≤ A.card * m t := by
    rw [card_eq_sum_card_fiberwise hg]
    trans ∑ _ ∈ A, m t
    · apply sum_le_sum
      intro a ha'
      refine le_trans ?_ (hmax _ ha')
      apply card_le_card_of_injOn (fun p => p.1)
      · rintro ⟨⟨b,c⟩,d,e⟩ hp
        obtain ⟨hp',hh⟩ := mem_filter.mp hp
        change d = a at hh
        obtain ⟨hp',hh'⟩ := mem_filter.mp hp'
        obtain ⟨hb,hd'⟩ := mem_product.mp hp'
        obtain ⟨hb,hE⟩ := mem_filter.mp hb
        obtain ⟨hb,hc⟩ := mem_product.mp hb
        have h₁ := hline c hc
        have h₂ := hline e (mem_product.mp (mem_filter.mp hd').1).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,hw hc⟩,hE⟩,?_,h₁⟩
        change (b-a)/r ∈ D
        change b+c=d+e at hh'
        rw [show b-a=(e-x)-(c-x) by linear_combination hh'+hh,sub_div]
        exact hd _ h₂ _ h₁
      · rintro ⟨u,b,c⟩ hp ⟨v,d,e⟩ hq he
        obtain rfl : u=v := he
        have h₁ := (mem_filter.mp (mem_filter.mp hp).1).2
        have h₂ := (mem_filter.mp (mem_filter.mp hq).1).2
        have h₃ : b=d := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        subst d
        have : c=e := add_left_cancel (show b+c=b+e from h₁.symm.trans h₂)
        subst e
        rfl
    · simp
  refine ⟨t,ht,?_⟩
  rw [mul_assoc]
  exact (Pivots.fiber_energy S f _ hf).trans (Nat.mul_le_mul_left _ he)


open Pivots

def cost (C : ℕ) := 2 * step (step (C^4))

theorem dense_grid {T : Finset F} {l C : ℕ} (hl : 0 < l)
    (hd : A.card * (4*l)^2 + 8*(B.card^2*l) ≤ (Walks.edges A B E)^2 / A.card)
    (ha : A.Nonempty) (ha' : A.card ≤ C*l) (hb : B.card ≤ C*l)
    (hdeg : ∀ b ∈ B, l ≤ #{a ∈ A | E a b})
    (ht : l ≤ T.card) (ht₀ : 0 ∈ T) (ht₁ : 1 ∈ T)
    (hπ : ∀ t ∈ T, (Walks.projection A B E t).card ≤ C*l)
    (hl' : 2*budget (C^4)*C < l) :
    ∃ (L : Subfield F) (D : Finset F),
      (L : Set F) = ↑D ∧ (↑T : Set F) ⊆ L ∧ l ≤ D.card ∧ D.card ≤ cost C * B.card ∧
      ∃ (r : F), r ≠ 0 ∧ ∃ t ∈ A, ∃ x ∈ B, l^2 ≤
        (cost C * C)^2 * (cell (points A B E) D r t x).card := by
  obtain ⟨U,hu,hul,hwalk⟩ := Walks.simultaneous A B E l hl hd ha
  have huc : U.card ≤ C*l := (card_le_card hu).trans hb
  have hn : U.Nonempty := card_pos.mp (hl.trans_le hul)
  have hc : 0 < C := Nat.pos_of_mul_pos_right (ha.card_pos.trans_le ha')
  have hg (t : F) (ht' : t ∈ T) : Good U (C^4) t := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hl 3)
    calc
      _ ≤ _ := hwalk t
      _ ≤ (C*l)^3*(C*l) := Nat.mul_le_mul (Nat.pow_le_pow_left (hπ 1 ht₁) _) (hπ t ht')
      _ = C^4*l*l^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hul)
  have hsize : 2*budget (C^4) ≤ U.card :=
    le_trans (Nat.le_mul_of_pos_right _ hc) (hl'.le.trans hul)
  have hbig : 2*budget (C^4)*U.card < T.card^2 := by
    calc
      _ ≤ 2*budget (C^4)*(C*l) := Nat.mul_le_mul_left _ huc
      _ = 2*budget (C^4)*C*l := by ring
      _ < l*l := Nat.mul_lt_mul_of_pos_right hl' hl
      _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_left ht _
  obtain ⟨L,hL,hTL,hsize',hgood⟩ := subfield hg ht₀ ht₁ hn hsize hbig
  let D := ratios T
  have htd : T ⊆ D := mem_ratios ht₀ ht₁
  have hd' := ht.trans (card_le_card htd)
  refine ⟨L,D,hL,hTL,hd',hsize'.trans (Nat.mul_le_mul_left _ (card_le_card hu)),?_⟩
  have hsize'' : cost C ≤ U.card := by
    apply le_trans _ hsize
    exact Nat.mul_le_mul_left _ ((le_step _).trans ((le_step _).trans (le_step _)))
  obtain ⟨x,hx,y,_,z,_,hyz,hc'⟩ :=
    coset_intersection hgood hsize'' hn (card_pos.mp (hl.trans_le hd'))
  let W := line U D x y z
  have hw : W ⊆ B := (filter_subset _ _).trans hu
  have hline (b) (h : b ∈ W) : (b-x)/(y-z) ∈ D := (mem_filter.mp h).2.2
  have hsub (a) (ha : a ∈ D) (b) (hb : b ∈ D) : a-b ∈ D := by
    have hh : ∀ t, t ∈ D ↔ t ∈ L := by
      intro t
      change t ∈ (↑D : Set F) ↔ t ∈ (L : Set F)
      rw [hL]
    exact (hh _).mpr (L.sub_mem ((hh _).mp ha) ((hh _).mp hb))
  obtain ⟨t,ht',he⟩ := grid_energy ha hw hline hsub E
  refine ⟨y-z,sub_ne_zero.mpr hyz,t,ht',x,hu hx,?_⟩
  have he' : l*l ≤ cost C * (points A W E).card := by
    have hh : l ≤ cost C * W.card := hd'.trans hc'
    calc
      _ ≤ cost C * W.card * l := Nat.mul_le_mul_right _ hh
      _ = cost C * (W.card*l) := mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ (lower (fun b hb => hdeg b (hw hb)))
  let Z := (cell (points A B E) D (y-z) t x).card
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hl 2)
  calc
    _ = (l*l)^2 := by ring
    _ ≤ (cost C * (points A W E).card)^2 := Nat.pow_le_pow_left he' 2
    _ = (cost C)^2 * (points A W E).card^2 := mul_pow ..
    _ ≤ (cost C)^2 * ((C*l)*(C*l)*Z) :=
      Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_right Z (Nat.mul_le_mul (hπ 1 ht₁) ha')))
    _ = (cost C*C)^2 * Z * l^2 := by ring

end Grid

end Design734
