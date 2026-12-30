import Coarse

open Finset

namespace Design734
namespace Orbit

variable {G I : Type} [Group G] [DecidableEq G] [Fintype G]
variable (H : I → Subgroup G) (S : I → Finset G)

def Decomposes : Prop :=
  ∀ d : G, d ≠ 1 → ∃! z : I × G × G,
    z.2.1 ∈ S z.1 ∧ z.2.2 ∈ S z.1 ∧ z.2.1 * d * z.2.2⁻¹ ∈ H z.1

def Separated : Prop :=
  ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, s * t⁻¹ ∈ H i → s = t

noncomputable def block (i : I) (g : G) : Finset G := by
  classical
  exact univ.filter (fun x => ∃ s ∈ S i, g⁻¹ * x * s⁻¹ ∈ H i)

omit [DecidableEq G] in
@[simp] theorem mem_block {i : I} {g x : G} :
    x ∈ block H S i g ↔ ∃ s ∈ S i, g⁻¹ * x * s⁻¹ ∈ H i := by
  classical
  simp [block]

omit [DecidableEq G] in
theorem same {i : I} {a b : G} (h : a⁻¹ * b ∈ H i) :
    block H S i a = block H S i b := by
  ext x
  rw [mem_block,mem_block]
  constructor
  · rintro ⟨s,hs,hx⟩
    refine ⟨s,hs,?_⟩
    convert (H i).mul_mem ((H i).inv_mem h) hx using 1
    group
  · rintro ⟨s,hs,hx⟩
    refine ⟨s,hs,?_⟩
    convert (H i).mul_mem h hx using 1
    group

theorem size (hsep : Separated H S) (i : I) (g : G) :
    (block H S i g).card = Nat.card (H i) * (S i).card := by
  classical
  let f : H i × G → G := fun z => g * z.1.val * z.2
  let T := (univ : Finset (H i)) ×ˢ S i
  have he : block H S i g = T.image f := by
    ext x
    rw [mem_block,mem_image]
    constructor
    · rintro ⟨s,hs,hx⟩
      refine ⟨(⟨_,hx⟩,s),mem_product.mpr ⟨mem_univ _,hs⟩,?_⟩
      simp only [f]
      group
    · rintro ⟨⟨h,s⟩,ht,rfl⟩
      refine ⟨s,(mem_product.mp ht).2,?_⟩
      simp [f,mul_assoc]
  have hi : Set.InjOn f T := by
    rintro ⟨a,s⟩ ha ⟨b,t⟩ hb h
    change g*a.val*s=g*b.val*t at h
    have hst : s * t⁻¹ ∈ H i := by
      have hh : s*t⁻¹ = a.val⁻¹*b.val := by
        calc
          _ = a.val⁻¹ * g⁻¹ * (g*a.val*s) * t⁻¹ := by group
          _ = _ := by rw [h]; group
      rw [hh]
      exact (H i).mul_mem ((H i).inv_mem a.property) b.property
    have heq := hsep i s (mem_product.mp ha).2 t (mem_product.mp hb).2 hst
    subst t
    exact Prod.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h))) rfl
  rw [he,card_image_of_injOn hi]
  simp [T,Nat.card_eq_fintype_card]

variable [Fintype I]

noncomputable def family : Finset (Finset G) :=
  univ.image (fun z : I × G => block H S z.1 z.2)

theorem pbd (hd : Decomposes H S) (hsep : Separated H S)
    (hs : ∀ i, 2 ≤ Nat.card (H i) * (S i).card) :
    (family H S).IsPairwiseBalancedDesign := by
  apply (pbd_iff _).mpr
  constructor
  · intro e he
    obtain ⟨⟨i,g⟩,_,rfl⟩ := mem_image.mp he
    rw [size H S hsep]
    exact hs i
  intro x y hxy
  obtain ⟨⟨i,s,t⟩,⟨hs',ht',hd'⟩,hu⟩ := hd (x⁻¹*y) (fun h => hxy (inv_mul_eq_one.mp h))
  refine ⟨block H S i (x*s⁻¹),⟨mem_image.mpr ⟨(i,x*s⁻¹),mem_univ _,rfl⟩,
    (mem_block H S).mpr ⟨s,hs',by simp [mul_assoc]⟩,
    (mem_block H S).mpr ⟨t,ht',by simpa [mul_assoc] using hd'⟩⟩,?_⟩
  rintro a ⟨ha,hx,hy⟩
  obtain ⟨⟨j,g⟩,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,hv'⟩ := (mem_block H S).mp hx
  obtain ⟨u,hu',hu''⟩ := (mem_block H S).mp hy
  have h : v * (x⁻¹*y) * u⁻¹ ∈ H j := by
    convert (H j).mul_mem ((H j).inv_mem hv') hu'' using 1
    group
  have heq : (j,v,u) = (i,s,t) := hu (j,v,u) ⟨hv,hu',h⟩
  obtain rfl : j = i := congrArg Prod.fst heq
  obtain rfl : v = s := congrArg (fun z => z.2.1) heq
  exact same H S (by simpa [mul_assoc] using hv')

omit [Fintype I] in
theorem orbit_bound (i : I) :
    (univ.image (block H S i)).card ≤ Nat.card (G ⧸ H i) := by
  classical
  let : Fintype (G ⧸ H i) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,← card_univ]
  refine le_trans (card_le_card ?_) (card_image_le (f :=
    fun z : G ⧸ H i => block H S i (Quotient.out z)))
  intro e he
  obtain ⟨g,_,rfl⟩ := mem_image.mp he
  refine mem_image.mpr ⟨(g : G ⧸ H i),mem_univ _,same H S ?_⟩
  exact (QuotientGroup.eq).mp (Quotient.out_eq _)



noncomputable def lengths (i : I) := Nat.card (H i) * (S i).card

theorem mem_family {b : Finset G} (hb : b ∈ family H S) :
    ∃ i g, block H S i g = b := by
  obtain ⟨⟨i,g⟩,_,h⟩ := mem_image.mp hb
  exact ⟨i,g,h⟩

theorem windows (hsep : Separated H S) {w M : ℕ}
    (hm : ∀ l : ℕ, (∑ i with l ≤ lengths H S i ∧ lengths H S i < l+w, (H i).index) ≤ M) :
    Windows (family H S) w M := by
  classical
  intro l
  let T := univ.filter (fun i => l ≤ lengths H S i ∧ lengths H S i < l+w)
  let F (i : I) := univ.image (block H S i)
  have he : {e ∈ family H S | l ≤ e.card ∧ e.card < l+w} ⊆ T.biUnion F := by
    intro b hb
    obtain ⟨hb,hk⟩ := mem_filter.mp hb
    obtain ⟨i,g,rfl⟩ := mem_family H S hb
    rw [size H S hsep] at hk
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hk⟩,mem_image.mpr ⟨g,mem_univ _,rfl⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans ((sum_le_sum ?_).trans (hm l)))
  intro i _
  rw [Subgroup.index_eq_card]
  exact orbit_bound H S i

theorem coarse_orbits (hd : Decomposes H S) (hsep : Separated H S)
    {w M n : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hn : (n:ℝ) = Fintype.card G*p) (hw : 1 ≤ w)
    (hsmall : ∀ i, lengths H S i < n)
    (hbig : ∀ i, 2 ≤ lengths H S i ∧ 64*(w:ℝ)^2 ≤ p*(1-p)*lengths H S i)
    (hm : ∀ l : ℕ, (∑ i with l ≤ lengths H S i ∧ lengths H S i < l+w, (H i).index) ≤ M)
    (hexp : (Fintype.card G + (1:ℝ))^2 < 2^w) :
    ∃ D : Finset (Finset (Fin n)), D.IsPairwiseBalancedDesign ∧
      (∀ e ∈ D, e.card < n) ∧ ∀ t : ℕ,
      (#{e ∈ D | e.card = t} : ℝ) ≤ 2*(4*M/(p*w)+w) := by
  apply coarse_thinning (pbd H S hd hsep (fun i => (hbig i).1)) _ hp hp' hn hw _
    (windows H S hsep hm) hexp
  · intro e he
    obtain ⟨i,g,rfl⟩ := mem_family H S he
    rw [size H S hsep]
    exact hsmall i
  · intro e he
    obtain ⟨i,g,rfl⟩ := mem_family H S he
    rw [size H S hsep]
    exact (hbig i).2




omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem different_conjugates (hd : Decomposes H S)
    {i j : I} {s t d : G} (hs : s ∈ S i) (ht : t ∈ S j) (hne : d ≠ 1)
    (hi : s*d*s⁻¹ ∈ H i) (hj : t*d*t⁻¹ ∈ H j) :
    i = j ∧ s = t := by
  have heq : (i,s,s) = (j,t,t) := (hd _ hne).unique ⟨hs,hs,hi⟩ ⟨ht,ht,hj⟩
  exact ⟨congrArg Prod.fst heq,congrArg (fun z => z.2.1) heq⟩

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem central_obstruction (hd : Decomposes H S) (hsub : ∀ i, ∃ a ∈ H i, a ≠ 1)
    {z : G} (hne : z ≠ 1) (hz : ∀ g, z*g=g*z) :
    ∃ i, z ∈ H i ∧ (S i).card = 1 := by
  obtain ⟨⟨i,s,t⟩,⟨hs,ht,h⟩,_⟩ := hd z hne
  change s*z*t⁻¹ ∈ H i at h
  obtain ⟨a,ha,ha'⟩ := hsub i
  have hd' : t⁻¹*a*t ≠ 1 := by
    intro heq
    apply ha'
    calc
      _ = t*(t⁻¹*a*t)*t⁻¹ := by group
      _ = 1 := by rw [heq]; group
  have hs' : s*(t⁻¹*a*t)*s⁻¹ ∈ H i := by
    convert (H i).mul_mem ((H i).mul_mem h ha) ((H i).inv_mem h) using 1
    rw [← hz s, mul_assoc z, hz (s*t⁻¹)]
    have hc := hz a
    calc
      _ = s*t⁻¹*(z*a)*z⁻¹*t*s⁻¹ := by rw [hc]; group
      _ = _ := by group
  have ht' : t*(t⁻¹*a*t)*t⁻¹ ∈ H i := by
    convert ha using 1
    group
  have he : s = t := (different_conjugates H S hd hs ht hd' hs' ht').2
  subst t
  have hc (g : G) : g*z*g⁻¹ = z := by rw [← hz g]; group
  rw [hc] at h
  refine ⟨i,h,card_eq_one.mpr ⟨s,?_⟩⟩
  ext u
  rw [mem_singleton]
  constructor
  · intro hu
    exact (different_conjugates H S hd hu hs hne (by rw [hc]; exact h)
      (by rw [hc]; exact h)).2
  · rintro rfl
    exact hs

end Orbit


end Design734
