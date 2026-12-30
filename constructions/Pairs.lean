import Design734

open Finset

namespace Design734
namespace Pairs

variable {X Y I : Type} [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

def slot (d a : Y) : Finset Y := {a,a+d}

def block (d : Y) (S : Finset X) (f : X → Y) (c : Y) : Finset (X × Y) :=
  S.biUnion (fun x => ({x} : Finset X) ×ˢ slot d (c+f x))

theorem mem_block {d c : Y} {S : Finset X} {f : X → Y} {x : X} {y : Y} :
    (x,y) ∈ block d S f c ↔ x ∈ S ∧ (y = c+f x ∨ y = c+f x+d) := by
  simp only [block,slot,mem_biUnion,mem_product,mem_singleton,mem_insert]
  constructor
  · rintro ⟨a,ha,rfl,h⟩
    exact ⟨ha,h⟩
  · exact fun h => ⟨x,h.1,rfl,h.2⟩

def len (d : Y) (S : Finset X) := if d = 0 then S.card else 2*S.card

theorem block_card (d : Y) (S : Finset X) (f : X → Y) (c : Y) :
    (block d S f c).card = len d S := by
  have hh (a : Y) : (slot d a).card = if d = 0 then 1 else 2 := by
    by_cases h : d = 0
    · simp [slot,h]
    · have h' : a ≠ a+d := by simpa [eq_comm] using h
      simp [slot,h,h']
  unfold block
  rw [card_biUnion]
  · simp only [card_product,card_singleton,one_mul,hh,sum_const,smul_eq_mul,len]
    split <;> simp [mul_comm]
  · intro x _ y _ hxy
    rw [Function.onFun,disjoint_left]
    rintro ⟨z,t⟩ hx hy
    exact hxy ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
      (mem_singleton.mp (mem_product.mp hy).1))

theorem same_block {d c : Y} (hd : d+d = 0) {S : Finset X} {f : X → Y}
    {x : X} {y : Y} (h : (x,y) ∈ block d S f c) :
    block d S f c = block d S f (y-f x) := by
  rcases (mem_block.mp h).2 with rfl|rfl
  · rw [add_sub_cancel_right]
  · rw [show c+f x+d-f x = c+d by abel]
    ext ⟨u,v⟩
    rw [mem_block,mem_block,show c+d+f u=c+f u+d by abel,add_assoc (c+f u),hd,add_zero,or_comm]

variable [Fintype Y] (R : Finset I) (D : I → Finset X) (s : I → Y) (f : I → X → Y)

def design : Finset (Finset (X × Y)) :=
  (R ×ˢ univ).image (fun z => block (s z.1) (D z.1) (f z.1) z.2)

def Internal : Prop :=
  ∀ (x : X) (b : Y), b ≠ 0 → ∃! i, i ∈ R ∧ x ∈ D i ∧ s i = b

def Cross : Prop :=
  ∀ x z : X, x ≠ z → ∀ b : Y, ∃! i, i ∈ R ∧ x ∈ D i ∧ z ∈ D i ∧
    (b = f i z - f i x ∨ b = f i z - f i x + s i)

omit [Fintype Y] [DecidableEq Y] in
theorem winner (hi : Internal R D s) (hc : Cross R D s f)
    {x z : X} {y w : Y} (hne : (x,y) ≠ (z,w)) :
    ∃! i, i ∈ R ∧ x ∈ D i ∧ z ∈ D i ∧
      (w-y = f i z - f i x ∨ w-y = f i z - f i x + s i) := by
  by_cases hx : x = z
  · subst z
    have hh : w-y ≠ 0 := sub_ne_zero.mpr (fun h => hne (Prod.ext rfl h.symm))
    simpa [hh,@eq_comm Y (w-y),and_assoc] using hi x (w-y) hh
  · exact hc x z hx (w-y)

theorem pbd (hd : ∀ i ∈ R, s i+s i = 0) (hsize : ∀ i ∈ R, 2 ≤ len (s i) (D i))
    (hi : Internal R D s) (hc : Cross R D s f) :
    (design R D s f).IsPairwiseBalancedDesign := by
  rw [pbd_iff]
  constructor
  · intro e he
    obtain ⟨⟨i,c⟩,hz,rfl⟩ := mem_image.mp he
    rw [block_card]
    exact hsize i (mem_product.mp hz).1
  · rintro ⟨x,y⟩ ⟨z,w⟩ hne
    obtain ⟨i,⟨hi,hx,hz,hw⟩,hu⟩ := winner R D s f hi hc hne
    refine ⟨block (s i) (D i) (f i) (y-f i x),⟨mem_image.mpr
      ⟨(i,y-f i x),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩,mem_block.mpr
      ⟨hx,Or.inl (by abel)⟩,mem_block.mpr ⟨hz,?_⟩⟩,?_⟩
    · rcases hw with hw|hw
      · left; linear_combination (norm := abel) hw
      · right; linear_combination (norm := abel) hw
    · rintro e ⟨he,h₁,h₂⟩
      obtain ⟨⟨j,c⟩,hj,rfl⟩ := mem_image.mp he
      have hj' := (mem_product.mp hj).1
      have heq := same_block (hd j hj') h₁
      rw [heq] at h₂ ⊢
      obtain ⟨hz',hw'⟩ := mem_block.mp h₂
      have he : j = i := by
        apply hu
        refine ⟨hj',(mem_block.mp h₁).1,hz',?_⟩
        rcases hw' with h|h
        · left; linear_combination (norm := abel) h
        · right; linear_combination (norm := abel) h
      exact he ▸ rfl

theorem count (t : ℕ) :
    #{e ∈ design R D s f | e.card = t} ≤
      #{i ∈ R | len (s i) (D i) = t} * Fintype.card Y := by
  let A := R.filter (fun i => len (s i) (D i) = t)
  let g (z : I × Y) := block (s z.1) (D z.1) (f z.1) z.2
  have hh : {e ∈ design R D s f | e.card = t} ⊆ (A ×ˢ univ).image g := by
    intro e he
    obtain ⟨he,ht⟩ := mem_filter.mp he
    obtain ⟨⟨i,c⟩,hi,rfl⟩ := mem_image.mp he
    rw [block_card] at ht
    exact mem_image.mpr ⟨(i,c),mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp hi).1,ht⟩,mem_univ _⟩,rfl⟩
  exact ((card_le_card hh).trans card_image_le).trans (by simp [A])


theorem to_finite [Fintype X] {n M : ℕ} (hn : Fintype.card X*Fintype.card Y = n)
    (hd : ∀ i ∈ R, s i+s i = 0)
    (hs : ∀ i ∈ R, 2 ≤ len (s i) (D i) ∧ len (s i) (D i) < n)
    (hi : Internal R D s) (hc : Cross R D s f)
    (hm : ∀ t, #{i ∈ R | len (s i) (D i) = t} ≤ M) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t, #{e ∈ G | e.card = t} ≤ M*Fintype.card Y := by
  let e : Fin n ≃ X × Y := Fintype.equivOfCardEq (by simpa using hn.symm)
  let H := design R D s f
  let g (U : Finset (X × Y)) := univ.filter (fun z => e z ∈ U)
  have he (U) : (g U).card = U.card := by
    rw [← card_map (f := e.toEmbedding)]
    congr 1
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact (mem_filter.mp hx).2
    · intro hz
      exact mem_map.mpr ⟨e.symm z,mem_filter.mpr ⟨mem_univ _,by simpa using hz⟩,
        e.apply_symm_apply _⟩
  have hp := pbd R D s f hd (fun i h => (hs i h).1) hi hc
  refine ⟨_,trace_pbd hp e.toEmbedding,?_,?_⟩
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := mem_image.mp (mem_filter.mp hU).1
    change (g V).card < n
    rw [he]
    obtain ⟨⟨i,c⟩,hi,rfl⟩ := mem_image.mp hV
    rw [block_card]
    exact (hs i (mem_product.mp hi).1).2
  · intro t
    have hu : {U ∈ traceFamily H e.toEmbedding | U.card = t} ⊆
        ({U ∈ H | U.card = t}).image g := by
      intro U hU
      obtain ⟨hU,ht⟩ := mem_filter.mp hU
      obtain ⟨V,hV,rfl⟩ := mem_image.mp (mem_filter.mp hU).1
      exact mem_image.mpr ⟨V,mem_filter.mpr ⟨hV,(he V).symm.trans ht⟩,rfl⟩
    exact (((card_le_card hu).trans card_image_le).trans (count R D s f t)).trans
      (Nat.mul_le_mul_right _ (hm t))

theorem pair_lengths (hc : Cross R D s f) {x z : X} (hx : x ≠ z) :
    (∑ i ∈ R, if x ∈ D i ∧ z ∈ D i then (if s i = 0 then 1 else 2) else 0) =
      Fintype.card Y := by
  classical
  let T := R.filter (fun i => x ∈ D i ∧ z ∈ D i)
  let A (i : I) := slot (s i) (f i z-f i x)
  have he (b : Y) : ∃! i, i ∈ T ∧ b ∈ A i := by
    simpa [T,A,slot,ExistsUnique,and_assoc] using hc x z hx b
  have hu : T.biUnion A = univ := eq_univ_of_forall (fun b => mem_biUnion.mpr (he b).exists)
  have hd : Set.PairwiseDisjoint (↑T) A := by
    intro i hi j hj hij
    rw [Function.onFun,disjoint_left]
    intro b hb hb'
    exact hij ((he b).unique ⟨hi,hb⟩ ⟨hj,hb'⟩)
  have hs (i : I) : (A i).card = if s i = 0 then 1 else 2 := by
    by_cases h : s i = 0
    · simp [A,slot,h]
    · have h' : f i z-f i x ≠ f i z-f i x+s i := by simpa [eq_comm] using h
      simp [A,slot,h,h']
  rw [← card_univ,← hu,card_biUnion hd,← sum_filter]
  exact sum_congr rfl fun i _ => (hs i).symm

end Pairs


end Design734
