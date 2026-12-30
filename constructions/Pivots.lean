import Mathlib

open Finset
open scoped Pointwise NNRat

namespace Design734
namespace Pivots

variable {F : Type} [Field F] [DecidableEq F]

def scaled (s : F) (U : Finset F) := U.image (fun z => s*z)

def Good (U : Finset F) (K : ℕ) (s : F) := (U - scaled s U).card ≤ K * U.card

theorem Good.mono {U : Finset F} {s : F} {K L : ℕ} (h : Good U K s) (hkl : K ≤ L) :
    Good U L s := Nat.le_trans h (Nat.mul_le_mul_right _ hkl)

theorem sub_swap (A B : Finset F) : (A-B).card = (B-A).card := by
  apply le_antisymm
  all_goals
    apply card_le_card_of_injOn Neg.neg _ neg_injective.injOn
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    rw [neg_sub]
    exact sub_mem_sub hb ha

variable {U : Finset F} {K : ℕ} {a b : F}

theorem Good.div (ha : Good U K a) (hb : Good U K b) (hu : U.Nonempty) (hn : b ≠ 0) :
    Good U (K^2) (a/b) := by
  have hs : (U-scaled (a/b) U).card ≤ (scaled b U-scaled a U).card := by
    refine card_le_card_of_injOn (fun x => b*x) ?_ (fun _ _ _ _ he => mul_left_cancel₀ hn he)
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    change b*(y-a/b*w) ∈ scaled b U-scaled a U
    rw [mul_sub,← mul_assoc b, mul_div_cancel₀ _ hn]
    exact sub_mem_sub (mem_image_of_mem _ hy) (mem_image_of_mem _ hw)
  have ht := ruzsa_triangle_inequality_sub_sub_sub (scaled b U) U (scaled a U)
  rw [sub_swap (scaled b U) U,sub_swap (scaled a U) U] at ht
  apply Nat.le_of_mul_le_mul_right _ hu.card_pos
  exact ((Nat.mul_le_mul_right _ hs).trans ht).trans ((Nat.mul_le_mul hb ha).trans (by apply le_of_eq; ring))

theorem Good.sub (ha : Good U K a) (hb : Good U K b) (h₁ : Good U K 1) (hu : U.Nonempty) :
    Good U ((3*K)^3) (a-b) := by
  let V := (U ∪ scaled a U) ∪ scaled b U
  have hv : (U-V).card ≤ 3*K*U.card := by
    have hs : U-V ⊆ ((U-U) ∪ (U-scaled a U)) ∪ (U-scaled b U) := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
      rcases mem_union.mp hy with hy|hy
      · rcases mem_union.mp hy with hy|hy
        · exact mem_union_left _ (mem_union_left _ (sub_mem_sub hx hy))
        · exact mem_union_left _ (mem_union_right _ (sub_mem_sub hx hy))
      · exact mem_union_right _ (sub_mem_sub hx hy)
    have h₀ : (U-U).card ≤ K * U.card := by simpa [Good,scaled] using h₁
    exact ((card_le_card hs).trans (card_union_le _ _)).trans
      ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h₀ ha)) hb).trans (by apply le_of_eq; ring))
  have hs : U-scaled (a-b) U ⊆ (2 : ℕ) • V - (1 : ℕ) • V := by
    rw [two_smul,one_smul]
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [show y-(a-b)*w = y+b*w-a*w by ring]
    exact sub_mem_sub (add_mem_add (mem_union_left _ (mem_union_left _ hy))
      (mem_union_right _ (mem_image_of_mem _ hw)))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hw)))
  apply le_trans (card_le_card hs)
  have hh := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hu V 2 1
  have he : (((U-V).card : ℚ≥0)/U.card) ≤ 3*K := by
    rw [div_le_iff₀ (by exact_mod_cast hu.card_pos)]
    exact_mod_cast hv
  have hf := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 3)
    (show (0:ℚ≥0) ≤ U.card by positivity)
  exact_mod_cast hh.trans hf



def collisions (U : Finset F) (s : F) :=
  (((U ×ˢ U) ×ˢ (U ×ˢ U))).filter fun z =>
    z.1.1 - s*z.1.2 = z.2.1 - s*z.2.2 ∧ z.1.2 ≠ z.2.2

omit [Field F] in
theorem fiber_energy {W : Type} [DecidableEq W] (Q : Finset W)
    (f : W → F) (T : Finset F) (hf : ∀ x ∈ Q, f x ∈ T) :
    Q.card^2 ≤ T.card * #{p ∈ Q ×ˢ Q | f p.1 = f p.2} := by
  let V (t : F) := Q.filter (fun x => f x=t)
  have he : Q.card = ∑ t ∈ T, (V t).card := card_eq_sum_card_fiberwise hf
  have hd : Set.PairwiseDisjoint (↑T) (fun t => V t ×ˢ V t) := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro x hi hj
    exact hij (((mem_filter.mp (mem_product.mp hi).1).2).symm.trans
      (mem_filter.mp (mem_product.mp hj).1).2)
  have hs : T.biUnion (fun t => V t ×ˢ V t) ⊆
      {p ∈ Q ×ˢ Q | f p.1 = f p.2} := by
    intro p hp
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hq⟩ := mem_product.mp ht
    obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    obtain ⟨hq,h₂⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,h₁.trans h₂.symm⟩
  have hh := card_le_card hs
  rw [card_biUnion hd] at hh
  simp_rw [card_product,← sq] at hh
  rw [he]
  exact (sq_sum_le_card_mul_sum_sq ..).trans (Nat.mul_le_mul_left _ hh)

theorem collision_lower (ha : Good U K a) (hn : 2*K ≤ U.card) (hu : U.Nonempty) :
    U.card^3 ≤ 2*K*(collisions U a).card := by
  let Q := U ×ˢ U
  let f (z : F × F) := z.1 - a*z.2
  have hf (x) (hx : x ∈ Q) : f x ∈ U-scaled a U :=
    sub_mem_sub (mem_product.mp hx).1 (mem_image_of_mem _ (mem_product.mp hx).2)
  have hs : {p ∈ Q ×ˢ Q | f p.1 = f p.2} ⊆ collisions U a ∪ Q.diag := by
    rintro ⟨⟨x,y⟩,⟨w,z⟩⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    by_cases h : y = z
    · change x - a*y = w - a*z at he
      subst z
      have hh := sub_left_inj.mp he
      subst w
      exact mem_union_right _ (mem_diag.mpr ⟨(mem_product.mp hp).1,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he,h⟩)
  have hh := (fiber_energy Q f _ hf).trans
    (Nat.mul_le_mul ha ((card_le_card hs).trans (card_union_le _ _)))
  rw [diag_card,show Q.card = U.card^2 by simp [Q,sq]] at hh
  apply Nat.le_of_mul_le_mul_left _ hu.card_pos
  nlinarith only [hh,Nat.mul_le_mul_right (U.card^3) hn]

theorem collision_disjoint {S : Finset F} :
    Set.PairwiseDisjoint (↑S) (collisions U) := by
  intro i _ j _ hij
  rw [Function.onFun,disjoint_left]
  intro z hi hj
  obtain ⟨_,h₁,hn⟩ := mem_filter.mp hi
  obtain ⟨_,h₂,_⟩ := mem_filter.mp hj
  apply hij
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination h₂-h₁

theorem good_bound {S : Finset F} (hs : ∀ a ∈ S, Good U K a)
    (hn : 2*K ≤ U.card) (hu : U.Nonempty) : S.card ≤ 2*K*U.card := by
  have hc : S.biUnion (collisions U) ⊆ (U ×ˢ U) ×ˢ (U ×ˢ U) := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hi).1
  have hh := card_le_card hc
  rw [card_biUnion collision_disjoint,card_product,card_product] at hh
  have hl := sum_le_sum (s := S) (fun a ha => collision_lower (hs a ha) hn hu)
  rw [sum_const,smul_eq_mul,← mul_sum] at hl
  have hn' := hu.card_pos
  apply Nat.le_of_mul_le_mul_right _ (show 0 < U.card^3 by positivity)
  nlinarith only [hl,Nat.mul_le_mul_left (2*K) hh]


def step (K : ℕ) := K + K^2 + (3*K)^3

theorem le_step (K : ℕ) : K ≤ step K := by unfold step; omega

theorem Good.next (ha : Good U K a) : Good U (step K) a := ha.mono (le_step K)

theorem Good.diff (ha : Good U K a) (hb : Good U K b) (h₁ : Good U K 1)
    (hu : U.Nonempty) : Good U (step K) (a-b) :=
  (ha.sub hb h₁ hu).mono (by unfold step; omega)

theorem Good.quot (ha : Good U K a) (hb : Good U K b) (h₀ : Good U K 0)
    (hu : U.Nonempty) : Good U (step K) (a/b) := by
  by_cases hn : b = 0
  · rw [hn,div_zero]
    exact h₀.next
  exact (ha.div hb hu hn).mono (by unfold step; omega)

def ratios (T : Finset F) := (T-T)/(T-T)

theorem mem_ratios {T : Finset F} (h₀ : 0 ∈ T) (h₁ : 1 ∈ T) : T ⊆ ratios T := by
  intro t ht
  simpa [ratios] using div_mem_div (sub_mem_sub ht h₀) (sub_mem_sub h₁ h₀)

theorem project_inj {T : Finset F} (ha : a ∉ ratios T) :
    Set.InjOn (fun p : F × F => p.1-a*p.2) (↑(T ×ˢ T)) := by
  rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw h
  change x-a*y = z-a*w at h
  by_cases he : y = w
  · subst w
    exact Prod.ext (sub_left_inj.mp h) rfl
  · have hh : a = (x-z)/(y-w) := by
      apply (eq_div_iff (sub_ne_zero.mpr he)).mpr
      linear_combination -h
    apply False.elim
    apply ha
    rw [hh]
    exact div_mem_div (sub_mem_sub (mem_product.mp hxy).1 (mem_product.mp hzw).1)
      (sub_mem_sub (mem_product.mp hxy).2 (mem_product.mp hzw).2)

def budget (K : ℕ) := step (step (step (step (step K))))

theorem pivot {T : Finset F} (ht : ∀ t ∈ T, Good U K t)
    (ht₀ : 0 ∈ T) (ht₁ : 1 ∈ T) (hu : U.Nonempty)
    (hn : 2*budget K ≤ U.card) (hm : 2*budget K*U.card < T.card^2)
    (ha : Good U (step (step (step K))) a) : a ∈ ratios T := by
  by_contra hb
  let S := (T ×ˢ T).image (fun p => p.1-a*p.2)
  have hs : ∀ b ∈ S, Good U (budget K) b := by
    intro b hb'
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hb'
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hc := (ht 0 ht₀).next.next.next
    have hi := (ht 1 ht₁).next.next.next
    have hv := (ht 1 ht₁).quot (ht y hy) (ht 0 ht₀) hu
    have hmul := ha.quot hv.next.next hc hu
    rw [one_div,div_inv_eq_mul] at hmul
    exact (ht x hx).next.next.next.next.diff hmul hi.next hu
  have hh := good_bound hs hn hu
  unfold S at hh
  rw [card_image_of_injOn (project_inj hb),card_product,← sq] at hh
  exact hm.not_ge hh

theorem subfield {T : Finset F} (ht : ∀ t ∈ T, Good U K t)
    (ht₀ : 0 ∈ T) (ht₁ : 1 ∈ T) (hu : U.Nonempty)
    (hn : 2*budget K ≤ U.card) (hm : 2*budget K*U.card < T.card^2) :
    ∃ D : Subfield F, (D : Set F) = (↑(ratios T) : Set F) ∧ (↑T : Set F) ⊆ D ∧
      (ratios T).card ≤ 2*step (step K)*U.card ∧
      ∀ a ∈ ratios T, Good U (step (step K)) a := by
  have h₀ := ht 0 ht₀
  have h₁ := ht 1 ht₁
  have hs : ∀ x ∈ T-T, Good U (step K) x := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    exact (ht a ha).diff (ht b hb) h₁ hu
  have hr : ∀ a ∈ ratios T, Good U (step (step K)) a := by
    intro a ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_div.mp ha
    exact (hs b hb).quot (hs c hc) h₀.next hu
  have hsub {a b : F} (ha : a ∈ ratios T) (hb : b ∈ ratios T) : a-b ∈ ratios T :=
    pivot ht ht₀ ht₁ hu hn hm ((hr a ha).diff (hr b hb) h₁.next.next hu)
  have hdiv {a b : F} (ha : a ∈ ratios T) (hb : b ∈ ratios T) : a/b ∈ ratios T :=
    pivot ht ht₀ ht₁ hu hn hm ((hr a ha).quot (hr b hb) h₀.next.next hu)
  have hz := mem_ratios ht₀ ht₁ ht₀
  have ho := mem_ratios ht₀ ht₁ ht₁
  have hneg {a : F} (ha : a ∈ ratios T) : -a ∈ ratios T := by simpa using hsub hz ha
  have hinv {a : F} (ha : a ∈ ratios T) : a⁻¹ ∈ ratios T := by simpa using hdiv ho ha
  let D : Subfield F :=
    { carrier := ↑(ratios T)
      zero_mem' := hz
      one_mem' := ho
      add_mem' := fun {a b} ha hb => by
        change a+b ∈ ratios T
        simpa using hsub ha (hneg hb)
      mul_mem' := fun {a b} ha hb => by
        change a*b ∈ ratios T
        simpa using hdiv ha (hinv hb)
      neg_mem' := fun ha => hneg ha
      inv_mem' := fun {a} ha => hinv ha }
  refine ⟨D,rfl,mem_ratios ht₀ ht₁,good_bound hr ?_ hu,hr⟩
  apply le_trans _ hn
  exact Nat.mul_le_mul_left _ ((le_step _).trans ((le_step _).trans (le_step _)))


def line (U D : Finset F) (x y z : F) :=
  U.filter fun w => y ≠ z ∧ (w-x)/(y-z) ∈ D

theorem coset_intersection {D : Finset F} (hs : ∀ a ∈ D, Good U K a)
    (hn : 2*K ≤ U.card) (hu : U.Nonempty) (hd : D.Nonempty) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧
      D.card ≤ 2*K*(line U D x y z).card := by
  let V := U ×ˢ (U ×ˢ U)
  let f (z : (F × F) × (F × F)) := (z.2.1,z.1.2,z.2.2)
  let g (t : F × F × F) := (line U D t.1 t.2.1 t.2.2).card
  let C := D.biUnion (collisions U)
  obtain ⟨⟨x,y,z⟩,hp,hmax⟩ := exists_max_image V g
    (hu.product (hu.product hu))
  have hf (p) (hp : p ∈ C) : f p ∈ V := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hi).1
    exact mem_product.mpr ⟨(mem_product.mp hb).1,
      mem_product.mpr ⟨(mem_product.mp ha).2,(mem_product.mp hb).2⟩⟩
  have hc : C.card ≤ U.card^3 * g (x,y,z) := by
    rw [card_eq_sum_card_fiberwise hf]
    apply le_trans (b := ∑ _ ∈ V, g (x,y,z))
    · apply sum_le_sum
      rintro ⟨a,b,c⟩ ht
      refine le_trans ?_ (hmax _ ht)
      apply card_le_card_of_injOn (fun p => p.1.1)
      · rintro ⟨⟨w,u⟩,v,d⟩ hw
        obtain ⟨hw',he⟩ := mem_filter.mp hw
        obtain ⟨rfl,rfl,rfl⟩ : v=a ∧ u=b ∧ d=c := by simpa [f] using he
        obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hw'
        obtain ⟨hp,he,hne⟩ := mem_filter.mp hp
        change u ≠ d at hne
        change w-i*u=v-i*d at he
        refine mem_filter.mpr ⟨(mem_product.mp (mem_product.mp hp).1).1,hne,?_⟩
        rw [show (w-v)/(u-d) = i by
          apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
          linear_combination he]
        exact hi
      · rintro ⟨⟨w,u⟩,v,d⟩ hp ⟨⟨r,s⟩,t,k⟩ hq he
        have hh := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        simp only [f,Prod.mk.injEq] at hh
        exact Prod.ext (Prod.ext he hh.2.1) (Prod.ext hh.1 hh.2.2)
    · simp [V]; apply le_of_eq; ring
  have hl := sum_le_sum (s := D) (fun a ha => collision_lower (hs a ha) hn hu)
  rw [sum_const,smul_eq_mul,← mul_sum,← card_biUnion collision_disjoint] at hl
  have h₁ : D.card ≤ 2*K*g (x,y,z) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hu.card_pos 3)
    change D.card * U.card^3 ≤ 2*K*C.card at hl
    nlinarith only [hl,Nat.mul_le_mul_left (2*K) hc]
  obtain ⟨hx,hp⟩ := mem_product.mp hp
  obtain ⟨hy,hz⟩ := mem_product.mp hp
  refine ⟨x,hx,y,hy,z,hz,?_,h₁⟩
  intro he
  subst z
  simp [g,line] at h₁
  exact hd.ne_empty h₁

end Pivots


end Design734
