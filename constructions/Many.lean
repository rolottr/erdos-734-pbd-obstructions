import Layers

open Finset

namespace Design734
namespace Many

variable {X I G : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype G]
  [AddCommGroup G] {D : I → G → Finset X} {v : I → X → G}

def Covers (D : I → G → Finset X) (v : I → X → G) : Prop :=
  ∀ x y, x ≠ y → ∀ t, ∃! i, x ∈ D i (t-v i x-v i y) ∧ y ∈ D i (t-v i x-v i y)

def Avoids (S : Finset (G × G)) : Prop :=
  ∀ x c r : G, r ≠ 0 → (x,c) ∈ S → (x+r,c) ∈ S →
    (x,c+r) ∈ S → (x+r,c-r) ∈ S → False

def flags (D : I → G → Finset X) (v : I → X → G) (i : I) :=
  univ.filter (fun z : X × G => z.1 ∈ D i (z.2-v i z.1-v i z.1))

def proj (v : I → X → G) (i j : I) (z : X × G) :=
  (v i z.1-v j z.1,z.2-v i z.1-v i z.1)

omit [Fintype I] in
theorem mem_flags {i : I} {z : X × G} :
    z ∈ flags D v i ↔ z.1 ∈ D i (z.2-v i z.1-v i z.1) := by
  simp [flags]

omit [Fintype X] [Fintype I] [Fintype G] in
theorem conflict (h : Covers D v) {i j : I} (hne : i ≠ j) {x y : X} {c : G}
    (hx : x ∈ D i c) (hy : y ∈ D i c)
    (hx' : x ∈ D j (c+(v i x-v j x)+(v i y-v j y)))
    (hy' : y ∈ D j (c+(v i x-v j x)+(v i y-v j y))) : x = y := by
  by_contra hxy
  apply hne
  apply (h x y hxy (c+v i x+v i y)).unique
  · rw [show c+v i x+v i y-v i x-v i y=c by abel]
    exact ⟨hx,hy⟩
  · rw [show c+v i x+v i y-v j x-v j y = c+(v i x-v j x)+(v i y-v j y) by abel]
    exact ⟨hx',hy'⟩

variable [DecidableEq G]

def shadow (U : Finset X) (D : I → G → Finset X) (v : I → X → G) (i j : I) :=
  ((flags D v i ∩ flags D v j).filter (fun z => z.1 ∈ U)).image (proj v i j)

omit [Fintype I] in
theorem shadow_inj (h : Covers D v) {i j : I} (hne : i ≠ j) :
    Set.InjOn (proj v i j) (↑(flags D v i ∩ flags D v j)) := by
  rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
  simp only [coe_inter,Set.mem_inter_iff,mem_coe,mem_flags,proj,Prod.mk.injEq] at hx hy he
  have hh : x = y := by
    refine conflict h hne hx.1 (he.2.symm ▸ hy.1) ?_ ?_
    · rw [← he.1,show b-v i x-v i x+(v i x-v j x)+(v i x-v j x)=b-v j x-v j x by abel]
      exact hx.2
    · rw [he.1,he.2,show c-v i y-v i y+(v i y-v j y)+(v i y-v j y)=c-v j y-v j y by abel]
      exact hy.2
  subst y
  exact Prod.ext rfl (sub_left_inj.mp (sub_left_inj.mp he.2))

omit [Fintype I] in
theorem shadow_info {U : Finset X} {i j : I} {a c : G} (hs : (a,c) ∈ shadow U D v i j) :
    ∃ x ∈ U, v i x-v j x = a ∧ x ∈ D i c ∧ x ∈ D j (c+a+a) := by
  obtain ⟨⟨x,b⟩,hx,he⟩ := mem_image.mp hs
  obtain ⟨hx,hxU⟩ := mem_filter.mp hx
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨x,hxU,rfl,mem_flags.mp hx,by
    simp only
    rw [show b-v i x-v i x+(v i x-v j x)+(v i x-v j x)=b-v j x-v j x by abel]
    exact mem_flags.mp hx'⟩

omit [Fintype I] in
theorem shadow_avoids {U : Finset X} (h : Covers D v) {i j : I} (hne : i ≠ j) :
    (hin : Set.InjOn (fun x => v i x-v j x) (↑U)) → Avoids (shadow U D v i j) := by
  intro hin a c r hr h₁ h₂ h₃ h₄
  obtain ⟨x,hxU,hx,hx₁,_⟩ := shadow_info h₁
  obtain ⟨y,hyU,hy,hy₁,_⟩ := shadow_info h₂
  obtain ⟨z,hzU,hz,_,hz₂⟩ := shadow_info h₃
  obtain ⟨w,hwU,hw,_,hw₂⟩ := shadow_info h₄
  have hz' : z = x := hin hzU hxU (hz.trans hx.symm)
  have hw' : w = y := hin hwU hyU (hw.trans hy.symm)
  subst z w
  have he : x = y := by
    apply conflict h hne hx₁ hy₁
    · rw [hx,hy,show c+a+(a+r)=c+r+a+a by abel]
      exact hz₂
    · rw [hx,hy,show c+a+(a+r)=c-r+(a+r)+(a+r) by abel]
      exact hw₂
  subst y
  exact hr (add_left_cancel (show a+r=a+0 by rw [← hy,hx,add_zero]))


omit [AddCommGroup G] in
theorem slice_bound (T : Finset (X × G)) (u : X → G) {E : ℕ}
    (hdeg : ∀ a, #{z ∈ T | u z.1 = a} ≤ Fintype.card G)
    (hcap : ∀ U : Finset X, Set.InjOn u (↑U) → #{z ∈ T | z.1 ∈ U} ≤ E) :
    T.card^2 ≤ Fintype.card X * (E * Fintype.card G) := by
  classical
  let d (x : X) := #{z ∈ T | z.1 = x}
  let A := univ.image u
  have ha (a : G) (ha : a ∈ A) :
      ∃ x : X, u x = a ∧ ∀ y, u y = a → d y ≤ d x := by
    obtain ⟨y,_,hy⟩ := mem_image.mp ha
    obtain ⟨x,hx,hx'⟩ := exists_max_image (univ.filter (fun y => u y = a)) d
      ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
    exact ⟨x,(mem_filter.mp hx).2,fun z hz => hx' z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  by_cases hn : Nonempty X
  · choose! f hf hf' using ha
    let U := A.image f
    have hu : Set.InjOn u (↑U) := by
      intro x hx y hy he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [hf a ha,hf b hb] at he
      exact congrArg f he
    have hsum : (∑ a ∈ A, d (f a)) ≤ E := by
      have hh : Set.InjOn f (↑A) := fun a ha b hb he =>
        (hf a ha).symm.trans ((congrArg u he).trans (hf b hb))
      rw [← sum_image hh]
      exact (sum_card_fiberwise_eq_card_filter T U Prod.fst).le.trans (hcap U hu)
    have hmass (a : G) (ha : a ∈ A) : (∑ x ∈ univ.filter (fun x => u x = a), d x ^2)
        ≤ d (f a) * Fintype.card G := by
      have ht : (∑ x ∈ univ.filter (fun x => u x = a), d x) ≤ Fintype.card G := by
        unfold d
        rw [sum_card_fiberwise_eq_card_filter]
        simpa using hdeg a
      refine le_trans ?_ (Nat.mul_le_mul_left (d (f a)) ht)
      rw [mul_sum]
      exact sum_le_sum fun x hx => by
        rw [sq]
        exact Nat.mul_le_mul_right _ (hf' a ha x (mem_filter.mp hx).2)
    have hd : T.card = ∑ x, d x :=
      card_eq_sum_card_fiberwise (fun z _ => mem_univ z.1)
    rw [hd]
    refine le_trans (sq_sum_le_card_mul_sum_sq ..) ?_
    rw [card_univ]
    apply Nat.mul_le_mul_left
    have hi := sum_le_sum hmass
    rw [sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem u hx),← sum_mul] at hi
    exact hi.trans (Nat.mul_le_mul_right _ hsum)
  · have ht : T = ∅ := eq_empty_of_forall_notMem fun z _ => hn ⟨z.1⟩
    simp [ht]

omit [Fintype I] in
theorem overlap (h : Covers D v) {i j : I} (hne : i ≠ j) {E : ℕ}
    (he : ∀ S : Finset (G × G), Avoids S → S.card ≤ E) :
    (flags D v i ∩ flags D v j).card^2 ≤ Fintype.card X * (E * Fintype.card G) := by
  let T := flags D v i ∩ flags D v j
  refine slice_bound T (fun x => v i x-v j x) ?_ ?_
  · intro a
    rw [← card_univ]
    apply card_le_card_of_injOn (fun z => (proj v i j z).2)
    · exact fun _ _ => mem_univ _
    · intro z hz w hw heq
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      exact shadow_inj h hne hz hw (Prod.ext (hz'.trans hw'.symm) heq)
  · intro U hU
    have hh := he _ (shadow_avoids h hne hU)
    unfold shadow at hh
    rw [card_image_of_injOn (shadow_inj h hne |>.mono (by exact_mod_cast filter_subset _ _))] at hh
    exact hh


theorem incidence (h : Covers D v) {E L : ℕ}
    (he : ∀ S : Finset (G × G), Avoids S → S.card ≤ E)
    (hl : Fintype.card X * (E * Fintype.card G) ≤ L^2) :
    (∑ i, ∑ b, (D i b).card) ≤
      Fintype.card X * Fintype.card G + Fintype.card I ^2 * L := by
  classical
  have hf (i : I) : (∑ b, (D i b).card) = (flags D v i).card := by
    have hc (b : G) : (D i b).card = ∑ x, if x ∈ D i b then 1 else 0 := by
      rw [← sum_filter]
      simp
    simp_rw [hc]
    rw [sum_comm]
    unfold flags
    rw [card_filter,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    exact (Fintype.sum_equiv ((Equiv.subRight (v i x)).trans (Equiv.subRight (v i x))) _ _
      (fun _ => rfl)).symm
  simp_rw [hf]
  suffices hh : ∀ J : Finset I, (∑ i ∈ J, (flags D v i).card) ≤
      (J.biUnion (flags D v)).card + J.card^2 * L by
    exact (hh univ).trans (Nat.add_le_add (by simpa using card_le_univ (univ.biUnion (flags D v))) (by rw [card_univ]))
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    let F := flags D v
    have hb : (F i ∩ J.biUnion F).card ≤ J.card * L := by
      have hs : F i ∩ J.biUnion F ⊆ J.biUnion (fun j => F i ∩ F j) := by
        intro z hz
        obtain ⟨hz,hz'⟩ := mem_inter.mp hz
        obtain ⟨j,hj,hz'⟩ := mem_biUnion.mp hz'
        exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hz,hz'⟩⟩
      refine ((card_le_card hs).trans card_biUnion_le).trans ?_
      apply le_trans (b := ∑ _ ∈ J, L)
      · apply sum_le_sum
        intro j hj
        have hn : i ≠ j := by rintro rfl; contradiction
        have hsq := (overlap h hn he).trans hl
        unfold F
        nlinarith
      · simp
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi]
    have hc := card_union_add_card_inter (F i) (J.biUnion F)
    change (F i).card + _ ≤ (F i ∪ J.biUnion F).card + _
    change (∑ i ∈ J, (F i).card) ≤ (J.biUnion F).card + _ at ih
    nlinarith


open Layers (pair pair_sum)

omit [DecidableEq G] in
theorem pairs (h : Covers D v) :
    (∑ i, ∑ b, (D i b).card*((D i b).card-1)) =
      Fintype.card G * Fintype.card X * (Fintype.card X-1) := by
  classical
  have hh (x y : X) (hxy : x ≠ y) :
      (∑ i, ∑ b, pair (D i b) x y) = Fintype.card G := by
    have hu (i : I) := Equiv.sum_comp ((Equiv.subRight (v i x)).trans (Equiv.subRight (v i y)))
      (fun b => pair (D i b) x y)
    simp_rw [← hu]
    rw [sum_comm]
    trans ∑ _ : G, 1
    · apply sum_congr rfl
      intro b _
      obtain ⟨i,hi,hui⟩ := h x y hxy b
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · exact ite_eq_left hi
      · intro j _ hj
        exact ite_eq_right (fun hj' => hj (hui j hj'))
    · simp
  have he (i : I) :
      (∑ b, (D i b).card*((D i b).card-1)) =
      ∑ x, ∑ y ∈ univ.erase x, ∑ b, pair (D i b) x y := by
    simp_rw [← pair_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [he]
  rw [sum_comm]
  trans ∑ _ : X, ((Fintype.card X-1)*Fintype.card G)
  · apply sum_congr rfl
    intro x _
    rw [sum_comm,sum_congr rfl (g := fun _ => Fintype.card G)
      (fun y hy => hh x y (mem_erase.mp hy).1.symm),sum_const,card_erase_of_mem (mem_univ _),
      card_univ,smul_eq_mul]
  · rw [sum_const,card_univ,smul_eq_mul]; ring

omit [DecidableEq X] [DecidableEq G] [AddCommGroup G] in
theorem high_rows {B w : ℕ} (hm : w+1 ≤ Fintype.card X) (f : G → Finset X)
    (hB : ∀ t, 2 ≤ t → #{b | (f b).card = t} ≤ B) :
    (∑ b, (f b).card*((f b).card-1)) ≤
      (Fintype.card X-(w+1))*(∑ b, (f b).card) + w*Fintype.card X*(w*B) := by
  classical
  let m := Fintype.card X
  have hm' : w+1 ≤ m := hm
  let A := univ.filter (fun b => m-w < (f b).card)
  have hc : A.card ≤ w*B := by
    have ht : Set.MapsTo (fun b => (f b).card) (↑A) (↑(Ioc (m-w) m)) := by
      exact fun _ hb => mem_Ioc.mpr ⟨(mem_filter.mp hb).2,card_le_univ _⟩
    rw [card_eq_sum_card_fiberwise ht]
    apply le_trans (b := ∑ _ ∈ Ioc (m-w) m, B)
    · apply sum_le_sum
      intro t ht
      have hh := (mem_Ioc.mp ht).1
      exact le_trans (card_le_card (filter_subset_filter _ (subset_univ A))) (hB t (by omega))
    · rw [sum_const,smul_eq_mul,Nat.card_Ioc,show m-(m-w) = w by omega]
  have hi (b : G) : (f b).card*((f b).card-1) ≤
      (m-(w+1))*(f b).card + if b ∈ A then w*m else 0 := by
    have hk : (f b).card ≤ m := card_le_univ _
    split
    · calc
        _ ≤ (f b).card*((m-(w+1))+w) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by nlinarith
    next h =>
      have : ¬ m-w < (f b).card := fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
      rw [add_zero,mul_comm (m-(w+1))]
      exact Nat.mul_le_mul_left _ (by omega)
  have hs := sum_le_sum (s := univ) (fun b _ => hi b)
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,filter_mem_eq_inter,univ_inter,
    smul_eq_mul,mul_comm A.card] at hs
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)


theorem obstruction (h : Covers D v) {E L B w : ℕ}
    (he : ∀ S : Finset (G × G), Avoids S → S.card ≤ E)
    (hl : Fintype.card X * (E * Fintype.card G) ≤ L^2)
    (hw : w+1 ≤ Fintype.card X)
    (hb : ∀ i t, 2 ≤ t → #{b | (D i b).card = t} ≤ B) :
    Fintype.card G * w ≤ Fintype.card I ^2 * L + Fintype.card I * w^2 * B := by
  let m := Fintype.card X
  let k := Fintype.card I
  have hh := sum_le_sum (s := univ) (fun i _ => high_rows hw (D i) (hb i))
  rw [pairs h,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul] at hh
  have hi := Nat.mul_le_mul_left (m-(w+1)) (incidence h he hl)
  have heq : Fintype.card X-1 = (Fintype.card X-(w+1))+w := by omega
  rw [heq] at hh
  have hcap := Nat.mul_le_mul_right (k^2*L) (Nat.sub_le m (w+1))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card X by omega)
  unfold m k at hcap
  nlinarith only [hh,hi,hcap]

section Polynomial

variable {K : Type} [Field K] [Fintype K]

def heights (f : X → K) (a : I → K) (p : I × K) (x : X) :=
  p.2*f x + a p.1*(f x)^2

omit [DecidableEq X] [Fintype X] in
theorem of_quadratic {A : I → K → Finset X} {a : I → K} {f : X → K} (hf : Function.Injective f)
    (h : diffCover univ (fun i => A i.1 i.2) (heights f a)) :
    Covers A (fun i x => a i*f x) := by
  intro x y hxy t
  let z := t*(f x-f y)
  have ht (i : I) (b : K) :
      heights f a (i,b) x - heights f a (i,b) y = z ↔ b = t-a i*f x-a i*f y := by
    constructor
    · intro he
      simp only [heights,z] at he
      apply mul_right_cancel₀ (sub_ne_zero.mpr (hf.ne hxy))
      linear_combination he
    · rintro rfl
      simp only [heights,z]
      ring
  obtain ⟨⟨i,b⟩,⟨_,hx,hy,hz⟩,hu⟩ := h x y hxy z
  have he := (ht i b).mp hz
  subst b
  refine ⟨i,⟨hx,hy⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  exact congrArg Prod.fst (hu (j,t-a j*f x-a j*f y) ⟨mem_univ _,hj,hj',(ht j _).mpr rfl⟩)

theorem quadratic_obstruction [DecidableEq K] {A : I → K → Finset X}
    {a : I → K} {f : X → K} (hf : Function.Injective f)
    (h : diffCover univ (fun i => A i.1 i.2) (heights f a)) {E L B w : ℕ}
    (he : ∀ S : Finset (K × K), Avoids S → S.card ≤ E)
    (hl : Fintype.card X * (E * Fintype.card K) ≤ L^2)
    (hw : w+1 ≤ Fintype.card X)
    (hb : ∀ i t, 2 ≤ t → #{b | (A i b).card = t} ≤ B) :
    Fintype.card K * w ≤ Fintype.card I ^2 * L + Fintype.card I * w^2 * B :=
  obstruction (of_quadratic hf h) he hl hw hb

end Polynomial


section Density

abbrev Letter := Bool × Bool

def LineFree {n : ℕ} (S : Finset (Fin n → Letter)) : Prop :=
  ∀ (T : Finset (Fin n)) (f : Fin n → Letter), T.Nonempty →
    (∀ a, (fun i => if i ∈ T then a else f i) ∈ S) → False

def Density (D n : ℕ) : Prop :=
  ∀ S : Finset (Fin n → Letter), LineFree S →
    S.card * D ≤ Fintype.card (Fin n → Letter)

omit [Fintype I] in
theorem steps [DecidableEq I] (U : Finset I) (hu : 2^U.card < Fintype.card G) :
    ∃ d : I → G, ∀ T ⊆ U, T.Nonempty → ∑ i ∈ T, d i ≠ 0 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,fun T h hh => by simp_all⟩
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi,pow_succ] at hu
    obtain ⟨d,hd⟩ := ih (by omega)
    let A := U.powerset.image (fun T => -∑ j ∈ T, d j)
    have ha : A.card < Fintype.card G := by
      exact lt_of_le_of_lt card_image_le (by rw [card_powerset]; omega)
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (show A.card < (univ : Finset G).card by
      simpa using ha)
    refine ⟨Function.update d i a,?_⟩
    intro T ht hn
    by_cases hit : i ∈ T
    · have hsub : T.erase i ⊆ U := by
        intro j hj
        exact (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      rw [← add_sum_erase _ _ hit,Function.update_self]
      have he : (∑ j ∈ T.erase i, Function.update d i a j) = ∑ j ∈ T.erase i, d j :=
        sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
      rw [he]
      exact fun he => ha (mem_image.mpr
        ⟨T.erase i,mem_powerset.mpr hsub,(eq_neg_of_add_eq_zero_left he).symm⟩)
    · have hsub : T ⊆ U := fun j hj =>
        (mem_insert.mp (ht hj)).resolve_left (by rintro rfl; contradiction)
      rw [sum_congr rfl (g := d) (fun j hj => Function.update_of_ne
        (show j ≠ i by rintro rfl; contradiction) _ _)]
      exact hd T hsub hn

def glyph (g : G) (a : Letter) : G × G :=
  (if a.1 then g else 0, if a.2 then (if a.1 then -g else g) else 0)

def path {n : ℕ} (d : Fin n → G) (f : Fin n → Letter) : G × G :=
  ∑ i, glyph (d i) (f i)

omit [DecidableEq G] [Fintype G] in
theorem path_line {n : ℕ} (d : Fin n → G) (T : Finset (Fin n)) (f : Fin n → Letter)
    (a : Letter) :
    path d (fun i => if i ∈ T then a else f i) =
    glyph (∑ i ∈ T, d i) a + ∑ i ∈ Tᶜ, glyph (d i) (f i) := by
  unfold path
  rw [← sum_add_sum_compl T]
  congr 1
  · rw [sum_congr rfl (g := fun i => glyph (d i) a)
      (fun i hi => by simp [hi])]
    rcases a with ⟨_|_,_|_⟩ <;> ext <;> simp [glyph,Prod.fst_sum,Prod.snd_sum,sum_neg_distrib]
  · exact sum_congr rfl fun i hi => by simp [mem_compl.mp hi]


theorem density_bound {n P : ℕ} (hD : Density P n) (hq : 2^n < Fintype.card G)
    {S : Finset (G × G)} (hs : Avoids S) :
    S.card * P ≤ Fintype.card G ^ 2 := by
  obtain ⟨d,hd⟩ := steps (G := G) (univ : Finset (Fin n)) (by simpa using hq)
  let W := Fin n → Letter
  let A (z : G × G) := univ.filter (fun f : W => path d f + z ∈ S)
  have hl (z : G × G) : LineFree (A z) := by
    intro T f ht ha
    let r := ∑ i ∈ T, d i
    let p := (∑ i ∈ Tᶜ, glyph (d i) (f i)) + z
    have hh (a) : glyph r a + p ∈ S := by
      have hh := (mem_filter.mp (ha a)).2
      rw [path_line,add_assoc] at hh
      exact hh
    have hh' (a) : ((glyph r a).1+p.1,(glyph r a).2+p.2) ∈ S := hh a
    apply hs p.1 p.2 r (hd T (subset_univ T) ht)
    · simpa [glyph] using hh' (false,false)
    · simpa [glyph,add_comm] using hh' (true,false)
    · simpa [glyph,add_comm] using hh' (false,true)
    · simpa [glyph,sub_eq_add_neg,add_comm] using hh' (true,true)
  have hi := sum_le_sum (s := univ) (fun z _ => hD _ (hl z))
  have hc : (∑ z, (A z).card) = Fintype.card W * S.card := by
    unfold A
    simp_rw [card_filter]
    rw [sum_comm]
    have hh (f : W) : (∑ z, if path d f + z ∈ S then 1 else 0) = S.card := by
      have he := Equiv.sum_comp (Equiv.addLeft (path d f)) (fun z => if z ∈ S then 1 else 0)
      exact he.trans (by rw [← sum_filter]; simp)
    simp_rw [hh]
    simp
  rw [← sum_mul,hc,sum_const,card_univ,smul_eq_mul,Fintype.card_prod] at hi
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := W))
  change Fintype.card W * S.card * P ≤ _ * Fintype.card W at hi
  nlinarith only [hi]



theorem scale {u d : ℕ} (hd : 0 < d) (hu : d ≤ u) :
    d * (u/d) ≤ u ∧ u < 2*d*(u/d) := by
  have hh := Nat.lt_mul_div_succ u hd
  have hpos : 1 ≤ u/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  exact ⟨Nat.mul_div_le u d,by nlinarith⟩

theorem finite_test {C q m k B : ℕ} (hc : 0 < C) (hm : m ≤ C*q)
    (hq : q ≤ C*m) (hk : k ≤ C) (hb : B ≤ C)
    (a d : ℕ) (ha : a = 4*C^2) (hd : d=4*a*C^2) (hqd : d ≤ q) :
    let w := q/a
    let L := q^2/d
    w+1 ≤ m ∧ k^2*L+k*w^2*B < q*w ∧ m*(q^2/(4*d^2*C)*q) ≤ L^2 := by
  intro w L
  have hpa : 0 < a := by rw [ha]; positivity
  have hpd : 0 < d := by rw [hd]; positivity
  have hca : C < a := by rw [ha]; nlinarith
  have had : a ≤ d := by
    rw [hd]
    nlinarith [Nat.mul_le_mul_left (4*a) (show 1 ≤ C^2 by nlinarith)]
  have hw : a*w ≤ q ∧ q < 2*a*w := scale hpa (had.trans hqd)
  have hl : d*L ≤ q^2 ∧ q^2 < 2*d*L := scale hpd (hqd.trans (by nlinarith))
  have hpq : 0 < q := by omega
  refine ⟨?_,?_,?_⟩
  · have hpm : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hpq hq)
    nlinarith
  · have h₁ : k^2 * L ≤ C^2*L := Nat.mul_le_mul_right L (Nat.pow_le_pow_left hk 2)
    have h₂ : k*w^2*B ≤ C^2*w^2 := by
      nlinarith only [Nat.mul_le_mul_right (w^2) (Nat.mul_le_mul hk hb)]
    have h₃ : 4*a*(C^2*L) ≤ q^2 := by rw [← mul_assoc,← hd]; exact hl.1
    have h₄ : 4*(C^2*w^2) ≤ q*w := by
      nlinarith only [Nat.mul_le_mul_right w (show 4*C^2*w ≤ q by rw [← ha]; exact hw.1)]
    have h₅ := Nat.mul_lt_mul_of_pos_left hw.2 hpq
    have h₆ := Nat.mul_le_mul_left a h₄
    apply lt_of_le_of_lt (Nat.add_le_add h₁ h₂)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*a by omega)
    nlinarith only [h₃,h₅,h₆,Nat.zero_le (a*q*w)]
  · let E := q^2/(4*d^2*C)
    have he : 4*d^2*C*E ≤ q^2 := Nat.mul_div_le _ _
    have hi := Nat.mul_le_mul_right (E*q) hm
    have hj := Nat.mul_le_mul_right (q^2) he
    have ht := Nat.pow_le_pow_left hl.2.le 2
    change m*(E*q) ≤ L^2
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*d^2 by positivity)
    nlinarith only [Nat.mul_le_mul_left (4*d^2) hi,hj,ht]


def DHJ4 : Prop := ∀ P : ℕ, 0 < P → ∃ n : ℕ, Density P n

theorem many_obstruction (hdhj : DHJ4) {C : ℕ} (hc : 0 < C) :
    ∃ Q : ℕ, ∀ {X I G : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype G]
      [AddCommGroup G] [DecidableEq G] (D : I → G → Finset X) (v : I → X → G),
      Q ≤ Fintype.card G → Fintype.card X ≤ C * Fintype.card G →
      Fintype.card G ≤ C * Fintype.card X → Fintype.card I ≤ C →
      (∀ i t, 2 ≤ t → #{b | (D i b).card = t} ≤ C) → ¬ Covers D v := by
  let a := 4*C^2
  let d := 4*a*C^2
  let P := 4*d^2*C
  have hp : 0 < P := by unfold P d a; positivity
  obtain ⟨n,hn⟩ := hdhj P hp
  refine ⟨max d (2^n+1),?_⟩
  intro X I G _ _ _ _ _ _ D v hq hm hq' hk hb h
  have hd : d ≤ Fintype.card G := (le_max_left _ _).trans hq
  have hn' : 2^n < Fintype.card G := (le_max_right _ _).trans hq
  have hh := finite_test hc hm hq' hk le_rfl a d rfl rfl hd
  refine hh.2.1.not_ge (obstruction h ?_ hh.2.2 hh.1 hb)
  intro S hs
  exact (Nat.le_div_iff_mul_le hp).mpr (density_bound hn hn' hs)

end Density
end Many

end Design734
