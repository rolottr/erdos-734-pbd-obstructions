import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

open Finset Filter

namespace Design734

variable {V I : Type} [DecidableEq V]

theorem pbd_iff (H : Finset (Finset V)) :
    H.IsPairwiseBalancedDesign ↔ (∀ e ∈ H, 2 ≤ e.card) ∧
      ∀ x y : V, x ≠ y → ∃! e, e ∈ H ∧ x ∈ e ∧ y ∈ e := by
  refine and_congr_right fun _ => ⟨fun h x y hxy => ?_, fun h S hS => ?_⟩
  · simpa [insert_subset_iff] using h {x,y} (by simp [hxy])
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
    simpa [insert_subset_iff] using h x y hxy

example : ({{0,1},{0,2},{1,2}} : Finset (Finset (Fin 3))).IsPairwiseBalancedDesign := by
  rw [pbd_iff]
  simp only [ExistsUnique]
  decide


def traceFamily {W : Type} [DecidableEq W] [Fintype W]
    (H : Finset (Finset V)) (f : W ↪ V) : Finset (Finset W) :=
  (H.image (fun e => univ.filter (fun x => f x ∈ e))).filter (fun e => 2 ≤ e.card)

theorem trace_pbd {W : Type} [DecidableEq W] [Fintype W] {H : Finset (Finset V)}
    (hH : H.IsPairwiseBalancedDesign) (f : W ↪ V) :
    (traceFamily H f).IsPairwiseBalancedDesign := by
  refine (pbd_iff _).mpr ⟨fun _ h => (mem_filter.mp h).2, ?_⟩
  intro x y hxy
  obtain ⟨e, ⟨he,hx,hy⟩, hu⟩ := (pbd_iff H).mp hH |>.2 _ _ (f.injective.ne hxy)
  let a := univ.filter (fun z => f z ∈ e)
  have ax : x ∈ a := mem_filter.mpr ⟨mem_univ _,hx⟩
  have ay : y ∈ a := mem_filter.mpr ⟨mem_univ _,hy⟩
  have ha : 2 ≤ a.card := one_lt_card.mpr ⟨x,ax,y,ay,hxy⟩
  refine ⟨a, ⟨mem_filter.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,ha⟩,ax,ay⟩, ?_⟩
  rintro b ⟨hb,bx,by'⟩
  obtain ⟨e',he',rfl⟩ := mem_image.mp (mem_filter.mp hb).1
  rw [hu e' ⟨he',(mem_filter.mp bx).2,(mem_filter.mp by').2⟩]

theorem intersect_le_one {H : Finset (Finset V)} (hH : H.IsPairwiseBalancedDesign)
    {e b : Finset V} (he : e ∈ H) (hb : b ∈ H) (hne : e ≠ b) : (e ∩ b).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  by_contra hxy
  have h := (pbd_iff H).mp hH |>.2 x y hxy
  exact hne (h.unique ⟨he,(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩
    ⟨hb,(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩)

theorem delete_inside_block {n : ℕ} [Fintype V] {H : Finset (Finset V)}
    (hH : H.IsPairwiseBalancedDesign) {b : Finset V} (hb : b ∈ H)
    (f : Fin n ↪ V) (hf : ∀ x : V, x ∉ b → x ∈ Set.range f)
    (hsize : ∀ e ∈ H, e.card < n) (t : ℕ) :
    (∀ e ∈ traceFamily H f, e.card < n) ∧
    #{e ∈ traceFamily H f | e.card = t} ≤
      #{e ∈ H | e.card = t} + #{e ∈ H | e.card = t+1} + 1 := by
  let g := fun e : Finset V => univ.filter (fun x => f x ∈ e)
  have hle (e : Finset V) : (g e).card ≤ e.card := by
    exact card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2) f.injective.injOn
  have hge (e : Finset V) (he : e ∈ H) (hne : e ≠ b) : e.card ≤ (g e).card + 1 := by
    have hs : e ⊆ (g e).map f ∪ (e ∩ b) := by
      intro x hx
      by_cases h : x ∈ b
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
      obtain ⟨y,rfl⟩ := hf x h
      exact mem_union_left _ (mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (by
      rw [card_map]
      exact Nat.add_le_add_left (intersect_le_one hH he hb hne) _))
  constructor
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact lt_of_le_of_lt (hle e) (hsize e he)
  · let T := insert b ({e ∈ H | e.card = t} ∪ {e ∈ H | e.card = t+1})
    have sub : {e ∈ traceFamily H f | e.card = t} ⊆ T.image g := by
      intro a ha
      obtain ⟨ha',ht⟩ := mem_filter.mp ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp ha').1
      refine mem_image.mpr ⟨e,?_,rfl⟩
      by_cases h : e = b
      · exact mem_insert.mpr (.inl h)
      have := hge e he h
      have := hle e
      change (g e).card = t at ht
      simp only [T, mem_insert, mem_union, mem_filter, he, true_and]
      omega
    exact (card_le_card sub).trans (card_image_le.trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1)))


theorem restrict_order {n M : ℕ} [Fintype V] {H : Finset (Finset V)}
    (hH : H.IsPairwiseBalancedDesign) {b : Finset V} (hb : b ∈ H)
    (hlo : n ≤ Fintype.card V) (hhi : Fintype.card V ≤ n + b.card)
    (hsize : ∀ e ∈ H, e.card < n) (hM : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ, #{e ∈ G | e.card = t} ≤ 2*M + 1 := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (s := b) (n := Fintype.card V - n)
    (by omega)
  have hc' : Fintype.card (Fin n) = Fintype.card ↥(univ \ s) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,hc]
    omega
  let i := Fintype.equivOfCardEq hc'
  let f : Fin n ↪ V := i.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ x : V, x ∉ b → x ∈ Set.range f := by
    intro x hx
    let x' : ↥(univ \ s) := ⟨x, mem_sdiff.mpr ⟨mem_univ _, fun h => hx (hs h)⟩⟩
    refine ⟨i.symm x', ?_⟩
    change (i (i.symm x')).val = x
    rw [i.apply_symm_apply]
  have h := delete_inside_block hH hb f hf hsize
  refine ⟨_,trace_pbd hH f,(h 0).1,fun t => ?_⟩
  have := (h t).2
  have ht := hM t
  have ht' := hM (t+1)
  omega

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [AddCommGroup Y]

def graph (D : Finset X) (h : X → Y) (c : Y) : Finset (X × Y) :=
  D.image (fun x => (x,h x + c))

@[simp] theorem mem_graph {D : Finset X} {h : X → Y} {c : Y} {x : X} {y : Y} :
    (x,y) ∈ graph D h c ↔ x ∈ D ∧ h x + c = y := by
  simp [graph]

@[simp] theorem card_graph (D : Finset X) (h : X → Y) (c : Y) :
    (graph D h c).card = D.card :=
  card_image_of_injective _ fun _ _ he => congrArg Prod.fst he

variable [Fintype X] [Fintype Y]

def column (x : X) : Finset (X × Y) := ({x} : Finset X) ×ˢ univ

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype X] in
@[simp] theorem mem_column {x x' : X} {y : Y} :
    (x',y) ∈ column x ↔ x' = x := by simp [column, eq_comm]

omit [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] [Fintype X] in
@[simp] theorem card_column (x : X) : (column (Y := Y) x).card = Fintype.card Y := by
  simp [column]

variable (R : Finset I) (D : I → Finset X) (h : I → X → Y)

def translates : Finset (Finset (X × Y)) :=
  (univ.image column) ∪ ((R ×ˢ univ).image (fun p => graph (D p.1) (h p.1) p.2))

def diffCover : Prop :=
  ∀ x x' : X, x ≠ x' → ∀ d : Y, ∃! i, i ∈ R ∧ x ∈ D i ∧ x' ∈ D i ∧ h i x - h i x' = d

theorem translate_pbd (hY : 2 ≤ Fintype.card Y) (hD : ∀ i ∈ R, 2 ≤ (D i).card)
    (hd : diffCover R D h) : (translates R D h).IsPairwiseBalancedDesign := by
  apply (pbd_iff _).mpr
  constructor
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      simpa using hY
    · obtain ⟨⟨i,c⟩,hi,rfl⟩ := mem_image.mp ha
      simpa using hD i (mem_product.mp hi).1
  · rintro ⟨x,y⟩ ⟨z,w⟩ hne
    by_cases hx : x = z
    · subst z
      refine ⟨column x,⟨mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩),
        by simp,by simp⟩,?_⟩
      rintro a ⟨ha,h1,h2⟩
      rcases mem_union.mp ha with ha|ha
      · obtain ⟨z,_,rfl⟩ := mem_image.mp ha
        rw [mem_column.mp h1]
      · obtain ⟨⟨i,c⟩,_,rfl⟩ := mem_image.mp ha
        exact (hne (Prod.ext rfl ((mem_graph.mp h1).2.symm.trans (mem_graph.mp h2).2))).elim
    · obtain ⟨i,⟨hi,hx',hz,he⟩,hu⟩ := hd x z hx (y-w)
      refine ⟨graph (D i) (h i) (y-h i x),⟨mem_union_right _ (mem_image.mpr
        ⟨(i,y-h i x),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩),
        mem_graph.mpr ⟨hx',by abel⟩,mem_graph.mpr ⟨hz,?_⟩⟩,?_⟩
      · rw [← sub_eq_zero]
        linear_combination (norm := abel) -he
      rintro a ⟨ha,h1,h2⟩
      rcases mem_union.mp ha with ha|ha
      · obtain ⟨u,_,rfl⟩ := mem_image.mp ha
        exact (hx ((mem_column.mp h1).trans (mem_column.mp h2).symm)).elim
      · obtain ⟨⟨j,c⟩,hj,rfl⟩ := mem_image.mp ha
        obtain ⟨hxj,hyj⟩ := mem_graph.mp h1
        obtain ⟨hzj,hwj⟩ := mem_graph.mp h2
        have hji := hu j ⟨(mem_product.mp hj).1,hxj,hzj,by rw [← hyj,← hwj]; abel⟩
        subst j
        simp only [← hyj,add_sub_cancel_left]


theorem translate_count (t : ℕ) :
    #{e ∈ translates R D h | e.card = t} ≤ Fintype.card X +
      #{i ∈ R | (D i).card = t} * Fintype.card Y := by
  let A := univ.image (column (X := X) (Y := Y))
  let B := {i ∈ R | (D i).card = t} ×ˢ (univ : Finset Y)
  let f := fun p : I × Y => graph (D p.1) (h p.1) p.2
  have hs : {e ∈ translates R D h | e.card = t} ⊆ A ∪ B.image f := by
    intro e he
    obtain ⟨he,ht⟩ := mem_filter.mp he
    rcases mem_union.mp he with ha|hb
    · exact mem_union_left _ ha
    obtain ⟨⟨i,c⟩,hi,rfl⟩ := mem_image.mp hb
    exact mem_union_right _ (mem_image.mpr ⟨(i,c),mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp hi).1, by simpa using ht⟩,mem_univ _⟩,rfl⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans (le_of_eq card_univ)
  · exact card_image_le.trans (le_of_eq (by simp [B]))

theorem rectangle {n B : ℕ} (x : X) (hY : 2 ≤ Fintype.card Y)
    (hD : ∀ i ∈ R, 2 ≤ (D i).card) (hd : diffCover R D h)
    (hm : ∀ t : ℕ, #{i ∈ R | (D i).card = t} ≤ B)
    (hn : n ≤ Fintype.card X * Fintype.card Y)
    (hn' : Fintype.card X * Fintype.card Y ≤ n + Fintype.card Y)
    (hx : Fintype.card X < n) (hy : Fintype.card Y < n) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ,
      #{e ∈ G | e.card = t} ≤ 2*(Fintype.card X + B * Fintype.card Y) + 1 := by
  apply restrict_order (translate_pbd R D h hY hD hd) (b := column x)
  · exact mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  · rwa [Fintype.card_prod]
  · rwa [Fintype.card_prod,card_column]
  · intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he
      simpa using hy
    · obtain ⟨⟨i,c⟩,_,rfl⟩ := mem_image.mp he
      simpa using lt_of_le_of_lt (card_le_univ (D i)) hx
  · intro t
    exact (translate_count R D h t).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hm t)) _)


def RectangleHyp (B K n : ℕ) : Prop :=
  ∃ (m r : ℕ) (A : Type) (_ : AddCommGroup A) (_ : DecidableEq A) (_ : Fintype A)
    (domains : Fin r → Finset (Fin m)) (heights : Fin r → Fin m → A),
    0 < m ∧ 2 ≤ Fintype.card A ∧
    (∀ i, 2 ≤ (domains i).card) ∧ diffCover univ domains heights ∧
    (∀ t, #{i | (domains i).card = t} ≤ B) ∧
    n ≤ m * Fintype.card A ∧ m * Fintype.card A ≤ n + Fintype.card A ∧
    m < n ∧ Fintype.card A < n ∧
    (m : ℝ) ≤ K * Real.sqrt n ∧ (Fintype.card A : ℝ) ≤ K * Real.sqrt n

theorem sufficient {B K : ℕ} (H : ∀ᶠ n in atTop, RectangleHyp B K n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ G | e.card = t}.card : ℝ) ≤ C * Real.sqrt n := by
  refine ⟨2 * (K + (B : ℝ)*K) + 1, by positivity, ?_⟩
  filter_upwards [H] with n hn
  obtain ⟨m,r,A,iA,dA,fA,D',h',hm,ha,hd,hc,hb,hlo,hhi,hx,hy,hx',hy'⟩ := hn
  obtain ⟨G,hG,hs,hM⟩ := rectangle univ D' h' ⟨0,hm⟩ ha (fun i _ => hd i) hc hb
    (by simpa) (by simpa) (by simpa) hy
  refine ⟨G,hG,hs,fun t => ?_⟩
  have hn1 : 1 ≤ Real.sqrt n := by
    have hh : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    simpa using Real.sqrt_le_sqrt hh
  have hc' := hM t
  rw [Fintype.card_fin] at hc'
  have hu : (#{e ∈ G | e.card = t} : ℝ) ≤ 2*((m : ℝ)+B*(Fintype.card A : ℝ))+1 := by
    exact_mod_cast hc'
  nlinarith [mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) B)]

end Design734
