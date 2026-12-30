module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-!
# Generating a linear space from a fixed pair

A restricted obstruction for Erdős problem 734. The principal quantitative
estimate is `trapped_power`. Its consequences for projections and the original
real cap are `projection_power`, `eventual_generation` and `eventual_injective`.
-/

@[expose] public section
namespace PBD734

/-!
Elementary incidence facts for the upstream pairwise balanced design predicate.
A closed set contains the entire block determined by each pair of its points.
-/

section Incidence
open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {S A B : Finset V}
  {x y : V} {M : ℕ}

def Closed (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ ⦃B⦄, B ∈ H → ∀ ⦃x y : V⦄, x ≠ y → x ∈ S → y ∈ S → x ∈ B → y ∈ B → B ⊆ S

def Cap (H : Finset (Finset V)) (M : ℕ) : Prop :=
  ∀ t : ℕ, (H.filter fun B => B.card = t).card ≤ M

theorem line (h : H.IsPairwiseBalancedDesign) (hne : x ≠ y) :
    ∃ B ∈ H, x ∈ B ∧ y ∈ B := by
  obtain ⟨B, ⟨hb, hp⟩, -⟩ := h.2 {x, y} (by simp [hne])
  exact ⟨B, hb, hp (by simp), hp (by simp)⟩

theorem line_unique (h : H.IsPairwiseBalancedDesign) (ha : A ∈ H) (hb : B ∈ H)
    (hne : x ≠ y) (hx : x ∈ A) (hy : y ∈ A) (hx' : x ∈ B) (hy' : y ∈ B) :
    A = B := by
  apply (h.2 {x, y} (by simp [hne])).unique
  · exact ⟨ha, insert_subset hx (singleton_subset_iff.mpr hy)⟩
  · exact ⟨hb, insert_subset hx' (singleton_subset_iff.mpr hy')⟩

theorem block_closed (h : H.IsPairwiseBalancedDesign) (hb : B ∈ H) : Closed H B := by
  intro A ha x y hxy hx hy hx' hy'
  exact (line_unique h ha hb hxy hx' hy' hx hy).le

theorem cap_interval (hc : Cap H M) (I : Finset ℕ) :
    (H.filter fun B => B.card ∈ I).card ≤ I.card * M := by
  calc
    _ ≤ (I.biUnion fun t => H.filter fun B => B.card = t).card := by
      apply card_le_card
      intro B hb
      obtain ⟨hB, ht⟩ := mem_filter.mp hb
      exact mem_biUnion.mpr ⟨_, ht, mem_filter.mpr ⟨hB, rfl⟩⟩
    _ ≤ ∑ t ∈ I, (H.filter fun B => B.card = t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ I, M := sum_le_sum fun t _ => hc t
    _ = _ := by simp

theorem pencil_sum (h : H.IsPairwiseBalancedDesign)
    (F : Finset (Finset V)) (hf : F ⊆ H)
    (hF : ∀ B ∈ F, x ∈ B ∧ B ⊆ S) :
    ∑ B ∈ F, (B.card - 1) ≤ S.card := by
  have hd : (F : Set (Finset V)).PairwiseDisjoint (fun B => B.erase x) := by
    intro B hb C hc hne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨hne', hzb⟩ := mem_erase.mp hz
    exact hne (line_unique h (hf hb) (hf hc) hne' hzb (hF B hb).1
      (mem_erase.mp hz').2 (hF C hc).1)
  calc
    _ = ∑ B ∈ F, (B.erase x).card :=
      sum_congr rfl fun B hb => (card_erase_of_mem (hF B hb).1).symm
    _ = (F.biUnion fun B => B.erase x).card := (card_biUnion hd).symm
    _ ≤ S.card := by
      apply card_le_card
      intro y hy
      obtain ⟨B, hb, hyb⟩ := mem_biUnion.mp hy
      exact (hF B hb).2 (mem_erase.mp hyb).2

theorem pencil_lower (h : H.IsPairwiseBalancedDesign) (hs : Closed H S)
    (ha : A ∈ H) (has : A ⊆ S) (hx : x ∈ S) (hxa : x ∉ A) :
    A.card ≤ (H.filter fun B => x ∈ B ∧ B ⊆ S).card := by
  have ex : ∀ y ∈ A, ∃ B ∈ H, x ∈ B ∧ y ∈ B := by
    intro y hy
    exact line h (by rintro rfl; contradiction)
  choose! f hf hfx hfy using ex
  have uniq : ∀ y ∈ A, ∀ z ∈ A, f y = f z → y = z := by
    intro y hy z hz he
    by_contra hne
    have e := line_unique h (hf y hy) ha hne (hfy y hy) (he.symm ▸ hfy z hz) hy hz
    exact hxa (e ▸ hfx y hy)
  apply card_le_card_of_injOn f
  · intro y hy
    have hne : x ≠ y := by rintro rfl; contradiction
    exact mem_filter.mpr ⟨hf y hy, hfx y hy, hs (hf y hy) hne hx (has hy) (hfx y hy) (hfy y hy)⟩
  · intro y hy z hz he
    exact uniq y hy z hz he

end Incidence

/-!
A short block splits a unit of mass equally among its points. In a small closed
set every point outside any largest block receives at least half a unit.
-/

section Mass
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {S A B : Finset V}
  {x : V} {M T : ℕ}

def share (B : Finset V) (x : V) : ℝ := if x ∈ B then 1 / (B.card : ℝ) else 0

def mass (H : Finset (Finset V)) (T : ℕ) (x : V) : ℝ :=
  ∑ B ∈ H.filter (fun B => B.card ≤ T), share B x

def Heavy (H : Finset (Finset V)) (T : ℕ) (x : V) : Prop := 1 / 2 ≤ mass H T x

theorem share_nonneg (B : Finset V) (x : V) : 0 ≤ share B x := by
  unfold share
  split <;> positivity

theorem share_total [Fintype V] (hb : 2 ≤ B.card) : ∑ x, share B x = 1 := by
  have hn : (B.card : ℝ) ≠ 0 := by exact_mod_cast (show B.card ≠ 0 by omega)
  simp [share, hn]

theorem heavy_bound [Fintype V] (h : H.IsPairwiseBalancedDesign) (hc : Cap H M)
    (D : Finset V) (hd : ∀ x ∈ D, Heavy H T x) :
    D.card ≤ 2 * M * T := by
  let F := H.filter (fun B => B.card ≤ T)
  have hc' : F.card ≤ T * M := by
    refine le_trans (card_le_card ?_) ((cap_interval hc (Icc 1 T)).trans ?_)
    · intro B hb
      obtain ⟨hb, ht⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hb, mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (h.1 B hb), ht⟩⟩
    · simp
  have hw : (D.card : ℝ) * (1/2) ≤ (F.card : ℝ) := calc
    _ = ∑ _x ∈ D, (1/2 : ℝ) := by simp
    _ ≤ ∑ x ∈ D, mass H T x := sum_le_sum hd
    _ ≤ ∑ x, mass H T x := sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun x _ _ => sum_nonneg fun B _ => share_nonneg B x)
    _ = ∑ B ∈ F, ∑ x, share B x := sum_comm
    _ = ∑ _B ∈ F, (1 : ℝ) :=
      sum_congr rfl fun B hb => share_total (h.1 B (mem_filter.mp hb).1)
    _ = _ := by simp
  have aux : D.card ≤ 2 * F.card := by
    exact_mod_cast (show (D.card : ℝ) ≤ 2 * (F.card : ℝ) by linarith)
  exact aux.trans ((Nat.mul_le_mul_left 2 hc').trans_eq (by ring))

theorem mass_lower (F : Finset (Finset V)) (hf : F ⊆ H) {a : ℕ}
    (ht : a ≤ T) (hF : ∀ B ∈ F, x ∈ B ∧ B.card ≤ a) :
    (F.card : ℝ) / a ≤ mass H T x := by
  calc
    _ = ∑ _B ∈ F, (1 : ℝ) / a := by simp [div_eq_mul_inv]
    _ ≤ ∑ B ∈ F, share B x := by
      apply sum_le_sum
      intro B hb
      obtain ⟨hx, hba⟩ := hF B hb
      have hpos : (0 : ℝ) < B.card := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
      simp only [share, hx]
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast hba)
    _ ≤ mass H T x := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro B hb
        exact mem_filter.mpr ⟨hf hb, ((hF B hb).2.trans ht)⟩
      · exact fun B _ _ => share_nonneg B x

theorem heavy_of_pair (hB : B ∈ H) (hx : x ∈ B) (h2 : B.card = 2)
    (ht : 2 ≤ T) : Heavy H T x := by
  have aux := mass_lower (H := H) (x := x) {B} (singleton_subset_iff.mpr hB)
    ht (by simpa using And.intro hx h2.le)
  simpa [Heavy] using aux

theorem heavy_off_largest (h : H.IsPairwiseBalancedDesign) (hs : Closed H S)
    (hsmall : 2 * S.card ≤ T^2) (ht : 2 ≤ T)
    (ha : A ∈ H) (has : A ⊆ S) (hmax : ∀ B ∈ H, B ⊆ S → B.card ≤ A.card)
    (hx : x ∈ S) (hxa : x ∉ A) : Heavy H T x := by
  let F := H.filter (fun B => x ∈ B ∧ B ⊆ S)
  have hF : ∀ B ∈ F, x ∈ B ∧ B ⊆ S := fun _ hb => (mem_filter.mp hb).2
  have hf : F ⊆ H := filter_subset _ _
  have hcount : A.card ≤ F.card := pencil_lower h hs ha has hx hxa
  have ha2 := h.1 A ha
  unfold Heavy
  by_cases hat : A.card ≤ T
  · apply le_trans _ (mass_lower F hf hat
      (fun B hb => ⟨(hF B hb).1, hmax B (hf hb) (hF B hb).2⟩))
    have ha' : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
    rw [le_div_iff₀ ha']
    linarith [show (A.card : ℝ) ≤ F.card by exact_mod_cast hcount]
  let L := F.filter fun B => ¬ B.card ≤ T
  let U := F.filter fun B => B.card ≤ T
  have hl : L ⊆ F := filter_subset _ _
  have hu : U ⊆ F := filter_subset _ _
  have bound : L.card * T ≤ S.card := calc
    _ = ∑ _B ∈ L, T := by simp
    _ ≤ ∑ B ∈ L, (B.card - 1) := by
      refine sum_le_sum fun B hb => ?_
      have hlt : ¬ B.card ≤ T := (mem_filter.mp hb).2
      omega
    _ ≤ _ := pencil_sum h L (hl.trans hf) (fun B hb => hF B (hl hb))
  have hl' : 2 * L.card ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < T)
    rw [mul_assoc, ← sq]
    exact (Nat.mul_le_mul_left 2 bound).trans hsmall
  have hc : U.card + L.card = F.card := card_filter_add_card_filter_not _
  have htu : T ≤ 2 * U.card := by omega
  apply le_trans _ (mass_lower U (hu.trans hf) le_rfl
    (fun B hb => ⟨(hF B (hu hb)).1, (mem_filter.mp hb).2⟩))
  have ht' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  rw [le_div_iff₀ ht']
  linarith [show (T : ℝ) ≤ 2 * U.card by exact_mod_cast htu]

end

end Mass

/-!
For any closed set the crossing blocks partition its cut. Their parts outside
the closed set form a packing of ordered pairs, allowing singletons.
-/

section Crossing
open Finset
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {S B : Finset V}
  {M R : ℕ}

def crossing (H : Finset (Finset V)) (S : Finset V) :=
  H.filter fun B => (B ∩ S).card = 1

theorem crossing_of_pair (hs : Closed H S) (hb : B ∈ H) {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (hxb : x ∈ B) (hyb : y ∈ B) : B ∈ crossing H S := by
  apply mem_filter.mpr
  refine ⟨hb, card_eq_one.mpr ⟨x, ?_⟩⟩
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_inter.mpr ⟨hxb, hx⟩, ?_⟩
  intro z hz
  obtain ⟨hzb, hzs⟩ := mem_inter.mp hz
  by_contra hne
  exact hy (hs hb hne hzs hx hzb hxb hyb)

theorem crossing_size (hb : B ∈ crossing H S) : (B \ S).card + 1 = B.card := by
  rw [← (mem_filter.mp hb).2]
  exact card_sdiff_add_card_inter B S

variable [Fintype V]

theorem cut_sum (h : H.IsPairwiseBalancedDesign) (hs : Closed H S) :
    ∑ B ∈ crossing H S, (B \ S).card = S.card * Sᶜ.card := by
  let f := fun B : Finset V => (B ∩ S) ×ˢ (B \ S)
  have he : (crossing H S).biUnion f = S ×ˢ Sᶜ := by
    ext ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨B, -, hp⟩ := mem_biUnion.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨(mem_inter.mp hx).2, mem_compl.mpr (mem_sdiff.mp hy).2⟩
    · intro hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have hy' := mem_compl.mp hy
      have hne : x ≠ y := by rintro rfl; contradiction
      obtain ⟨B, hb, hxb, hyb⟩ := line h hne
      exact mem_biUnion.mpr ⟨B, crossing_of_pair hs hb hx hy' hxb hyb,
        mem_product.mpr ⟨mem_inter.mpr ⟨hxb, hx⟩, mem_sdiff.mpr ⟨hyb, hy'⟩⟩⟩
  have hd : (crossing H S : Set (Finset V)).PairwiseDisjoint f := by
    intro A ha B hb hne
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hpa hpb
    obtain ⟨hx, hy⟩ := mem_product.mp hpa
    obtain ⟨hx', hy'⟩ := mem_product.mp hpb
    have hxy : x ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ (mem_inter.mp hx).2)
    exact hne (line_unique h (mem_filter.mp ha).1 (mem_filter.mp hb).1 hxy
      (mem_inter.mp hx).1 (mem_sdiff.mp hy).1 (mem_inter.mp hx').1 (mem_sdiff.mp hy').1)
  calc
    _ = ∑ B ∈ crossing H S, (f B).card := by
      refine sum_congr rfl fun B hb => ?_
      simp [f, (mem_filter.mp hb).2]
    _ = _ := by rw [← card_biUnion hd, he, card_product]

theorem exterior_pairs (h : H.IsPairwiseBalancedDesign) (S : Finset V) :
    ∑ B ∈ crossing H S, (B \ S).card * ((B \ S).card - 1) ≤ Sᶜ.card * (Sᶜ.card - 1) := by
  let f := fun B : Finset V => (B \ S).offDiag
  have hd : (crossing H S : Set (Finset V)).PairwiseDisjoint f := by
    intro A ha B hb hne
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hpa hpb
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hpa
    obtain ⟨hx', hy', -⟩ := mem_offDiag.mp hpb
    exact hne (line_unique h (mem_filter.mp ha).1 (mem_filter.mp hb).1 hxy
      (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (mem_sdiff.mp hx').1 (mem_sdiff.mp hy').1)
  have hs : (crossing H S).biUnion f ⊆ Sᶜ.offDiag := by
    rintro ⟨x,y⟩ hp
    obtain ⟨B, -, hp⟩ := mem_biUnion.mp hp
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨mem_compl.mpr (mem_sdiff.mp hx).2,
      mem_compl.mpr (mem_sdiff.mp hy).2, hxy⟩
  have hcard : ∀ X : Finset V, X.offDiag.card = X.card * (X.card - 1) := by
    intro X
    simp [Nat.mul_sub]
  calc
    _ = ∑ B ∈ crossing H S, (f B).card := sum_congr rfl fun B _ => (hcard _).symm
    _ = ((crossing H S).biUnion f).card := (card_biUnion hd).symm
    _ ≤ _ := (card_le_card hs).trans_eq (hcard _)

theorem crossing_bound (h : H.IsPairwiseBalancedDesign) (hs : Closed H S)
    (hc : Cap H M) (R : ℕ) :
    R * (S.card * Sᶜ.card) ≤ M * R^3 + Sᶜ.card * (Sᶜ.card - 1) := by
  let F := crossing H S
  let U := F.filter fun B => (B \ S).card ≤ R
  let L := F.filter fun B => ¬ (B \ S).card ≤ R
  have hU : U.card ≤ R * M := by
    have sub : U ⊆ H.filter (fun B => B.card ∈ Icc 2 (R+1)) := by
      intro B hb
      obtain ⟨hb', hsmall⟩ := mem_filter.mp hb
      have hB := (mem_filter.mp hb').1
      exact mem_filter.mpr ⟨hB, mem_Icc.mpr ⟨h.1 B hB,
        (crossing_size hb').symm.le.trans (Nat.add_le_add_right hsmall 1)⟩⟩
    refine (card_le_card sub).trans ((cap_interval hc _).trans_eq ?_)
    simp [Nat.card_Icc]
  have low : (∑ B ∈ U, R * (B \ S).card) ≤ M * R^3 := calc
    _ ≤ ∑ _B ∈ U, R * R :=
      sum_le_sum fun _ hb => Nat.mul_le_mul_left R (mem_filter.mp hb).2
    _ = U.card * (R * R) := by simp
    _ ≤ R * M * (R * R) := Nat.mul_le_mul_right _ hU
    _ = _ := by ring
  have high : (∑ B ∈ L, R * (B \ S).card) ≤ Sᶜ.card * (Sᶜ.card - 1) := calc
    _ ≤ ∑ B ∈ L, (B \ S).card * ((B \ S).card - 1) := by
      apply sum_le_sum
      intro B hb
      have hlt : ¬ (B \ S).card ≤ R := (mem_filter.mp hb).2
      rw [mul_comm R]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ ∑ B ∈ F, (B \ S).card * ((B \ S).card - 1) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := exterior_pairs h S
  rw [← cut_sum h hs, mul_sum, ← sum_filter_add_sum_filter_not F (fun B => (B \ S).card ≤ R)]
  exact Nat.add_le_add low high

/-- Uniform test for an upper bound on the size of every proper closed set. -/
theorem closed_bound (h : H.IsPairwiseBalancedDesign) (hs : Closed H S)
    (hp : S.card < Fintype.card V) (hc : Cap H M) {K : ℕ}
    (hm : 2 * M < Fintype.card V) (hr : 0 < R)
    (budget : 2 * M * R^3 + 2 * (Fintype.card V)^2 ≤ K * Fintype.card V * R) :
    S.card ≤ K := by
  let m := S.card
  let d := Sᶜ.card
  let n := Fintype.card V
  have he : m + d = n := card_add_card_compl S
  have hd : 0 < d := by change m < n at hp; omega
  by_cases hmd : d ≤ m
  · have h1 : m*d ≤ M + d*(d-1) := by simpa [m, d] using crossing_bound h hs hc 1
    have hl := Nat.mul_le_mul_right (d-1) hmd
    have he' : m*d = m + m*(d-1) := by
      calc
        _ = m * (1 + (d-1)) := congrArg (m * ·) (by omega)
        _ = _ := by ring
    change 2*M < n at hm
    omega
  have h2 : R * (m*d) ≤ M*R^3 + d*(d-1) := crossing_bound h hs hc R
  have hn : n ≤ 2*d := by omega
  have hnd : d ≤ n := by omega
  have hb : d*(d-1) ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul hnd (by omega)
  change m ≤ K
  apply Nat.le_of_mul_le_mul_right _ hr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  calc
    m * R * n ≤ m * R * (2*d) := Nat.mul_le_mul_left _ hn
    _ = 2 * (R * (m*d)) := by ring
    _ ≤ 2 * (M*R^3 + n^2) := Nat.mul_le_mul_left 2 (h2.trans (Nat.add_le_add_left hb _))
    _ = 2*M*R^3 + 2*n^2 := by ring
    _ ≤ K*n*R := budget
    _ = K*R*n := by ring

end Crossing

/-!
For any fixed pair, count third points trapped in a proper closed set with
that pair. The sets may be different and need not form a partition.
-/

section Generation
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {L : Finset V}
  {x y z u : V} {M T : ℕ}

def OnlyLight (H : Finset (Finset V)) (T : ℕ) (u z : V) : Prop :=
  ¬ Heavy H T z ∧ ∃ B ∈ H, u ∈ B ∧ z ∈ B ∧ ∀ w ∈ B, w ≠ z → Heavy H T w

theorem onlyLight_witness (h : H.IsPairwiseBalancedDesign) (ht : 2 ≤ T)
    (hz : OnlyLight H T u z) :
    ∃ w, Heavy H T w ∧ w ≠ u ∧
      ∃ B ∈ H, u ∈ B ∧ w ∈ B ∧ z ∈ B ∧ ∀ v ∈ B, v ≠ z → Heavy H T v := by
  obtain ⟨hl, B, hb, hu, hz, hh⟩ := hz
  have hb' : B.card ≠ 2 := fun he => hl (heavy_of_pair hb hz he ht)
  have ex : ∃ w ∈ B, w ≠ u ∧ w ≠ z := by
    by_contra! hbad
    have hs : B ⊆ {u,z} := by
      intro w hw
      by_cases hw' : w = u
      · simp [hw']
      · simp [hbad w hw hw']
    have hle : B.card ≤ 2 := (card_le_card hs).trans
      ((card_insert_le _ _).trans (by simp))
    exact hb' (le_antisymm hle (h.1 B hb))
  obtain ⟨w, hw, hwu, hwz⟩ := ex
  exact ⟨w, hh w hw hwz, hwu, B, hb, hu, hw, hz, hh⟩

theorem onlyLight_bound (h : H.IsPairwiseBalancedDesign) (ht : 2 ≤ T)
    (hc : Cap H M) (u : V) (E : Finset V) (he : ∀ z ∈ E, OnlyLight H T u z)
    [Fintype V] : E.card ≤ 2 * M * T := by
  classical
  let _ : Inhabited V := ⟨u⟩
  have ex := fun z hz => onlyLight_witness h ht (he z hz)
  choose! f hf hne hfB using ex
  let D := univ.filter (Heavy H T)
  refine le_trans (b := D.card) ?_ (heavy_bound h hc D fun _ hw => (mem_filter.mp hw).2)
  apply card_le_card_of_injOn f
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _, hf z hz⟩
  · intro a ha b hb heq
    obtain ⟨A, hA, huA, hwA, haA, hlA⟩ := hfB a ha
    obtain ⟨B, hB, huB, hwB, hbB, -⟩ := hfB b hb
    rw [← heq] at hwB
    have e := line_unique h hA hB (hne a ha) hwA huA hwB huB
    subst B
    by_contra hab
    exact (he b hb).1 (hlA b hbB (Ne.symm hab))

variable [Fintype V]

def Trapped (H : Finset (Finset V)) (x y z : V) : Prop :=
  ∃ S : Finset V, Closed H S ∧ S.card < Fintype.card V ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S

theorem light_dichotomy (h : H.IsPairwiseBalancedDesign) (ht : 2 ≤ T)
    (hsmall : ∀ S, Closed H S → S.card < Fintype.card V → 2 * S.card ≤ T^2)
    (hxy : x ≠ y) (hL : L ∈ H) (hx : x ∈ L) (hy : y ∈ L)
    (hz : Trapped H x y z) (hzL : z ∉ L) (hl : ¬ Heavy H T z) :
    OnlyLight H T x z ∨ OnlyLight H T y z := by
  classical
  obtain ⟨S, hs, hprop, hxs, hys, hzs⟩ := hz
  let I := H.filter (fun B => B ⊆ S)
  have hli : L ∈ I := mem_filter.mpr ⟨hL, hs hL hxy hxs hys hx hy⟩
  obtain ⟨A, ha, hmax⟩ := exists_max_image I card ⟨L, hli⟩
  obtain ⟨haH, has⟩ := mem_filter.mp ha
  have hon : ∀ v ∈ S, v ∉ A → Heavy H T v := by
    intro v hv hva
    exact heavy_off_largest h hs (hsmall _ hs hprop) ht haH has
      (fun B hb hbs => hmax B (mem_filter.mpr ⟨hb, hbs⟩)) hv hva
  have hza : z ∈ A := by
    by_contra hz'
    exact hl (hon z hzs hz')
  have aux : ∀ u ∈ S, u ∉ A → OnlyLight H T u z := by
    intro u hus hua
    have hne : u ≠ z := by rintro rfl; contradiction
    obtain ⟨B, hb, hub, hzb⟩ := line h hne
    refine ⟨hl, B, hb, hub, hzb, ?_⟩
    intro w hw hwz
    apply hon w (hs hb hne hus hzs hub hzb hw)
    intro hwa
    have e := line_unique h hb haH hwz hw hzb hwa hza
    exact hua (e ▸ hub)
  by_cases hxa : x ∈ A
  · right
    apply aux y hys
    intro hya
    have e := line_unique h haH hL hxy hxa hya hx hy
    exact hzL (e ▸ hza)
  · exact Or.inl (aux x hxs hxa)

/-- A finite bound uniform in the pair. Counts only points off its block. -/
theorem generation_bound (h : H.IsPairwiseBalancedDesign) (hc : Cap H M) (ht : 2 ≤ T)
    (hsmall : ∀ S, Closed H S → S.card < Fintype.card V → 2 * S.card ≤ T^2)
    (hxy : x ≠ y) (hL : L ∈ H) (hx : x ∈ L) (hy : y ∈ L)
    (Z : Finset V) (hz : ∀ z ∈ Z, Trapped H x y z ∧ z ∉ L) :
    Z.card ≤ 6 * M * T := by
  classical
  let D := Z.filter (Heavy H T)
  let E := Z.filter (OnlyLight H T x)
  let F := Z.filter (OnlyLight H T y)
  have hd : D.card ≤ 2*M*T := heavy_bound h hc D fun _ hw => (mem_filter.mp hw).2
  have he : E.card ≤ 2*M*T := onlyLight_bound h ht hc x E fun _ hw => (mem_filter.mp hw).2
  have hf : F.card ≤ 2*M*T := onlyLight_bound h ht hc y F fun _ hw => (mem_filter.mp hw).2
  have hs : Z ⊆ D ∪ (E ∪ F) := by
    intro z hZ
    by_cases hw : Heavy H T z
    · exact mem_union_left _ (mem_filter.mpr ⟨hZ, hw⟩)
    obtain ⟨htz, ho⟩ := hz z hZ
    apply mem_union_right
    rcases light_dichotomy h ht hsmall hxy hL hx hy htz ho hw with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hZ, hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hZ, hl⟩)
  calc
    _ ≤ (D ∪ (E ∪ F)).card := card_le_card hs
    _ ≤ D.card + (E ∪ F).card := card_union_le _ _
    _ ≤ D.card + (E.card + F.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ 2*M*T + (2*M*T + 2*M*T) := Nat.add_le_add hd (Nat.add_le_add he hf)
    _ = _ := by ring

end

end Generation

/-!
A fixed pair whose every extension is trapped forces a power-law lower bound
on the largest multiplicity. This is a restricted obstruction for Erdős 734.
-/

section Obstruction
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)}
  {M K R T : ℕ} {x y : V}

theorem trapped_bound (h : H.IsPairwiseBalancedDesign) (hc : Cap H M)
    (hp : ∀ B ∈ H, B.card < Fintype.card V)
    (hxy : x ≠ y) (hall : ∀ z, Trapped H x y z)
    (hm : 2*M < Fintype.card V) (hr : 0 < R) (ht : 2 ≤ T) (hk : 2*K ≤ T^2)
    (budget : 2*M*R^3 + 2*(Fintype.card V)^2 ≤ K * Fintype.card V * R) :
    Fintype.card V ≤ K + 6*M*T := by
  obtain ⟨L, hL, hx, hy⟩ := line h hxy
  have sm : ∀ S, Closed H S → S.card < Fintype.card V → 2 * S.card ≤ T^2 :=
    fun _ hs hs' => (Nat.mul_le_mul_left 2 (closed_bound h hs hs' hc hm hr budget)).trans hk
  have hsize := closed_bound h (block_closed h hL) (hp L hL) hc hm hr budget
  have hgen := generation_bound h hc ht sm hxy hL hx hy Lᶜ
    (fun z hz => ⟨hall z, mem_compl.mp hz⟩)
  exact (card_add_card_compl L).symm.le.trans (Nat.add_le_add hsize hgen)

theorem scale_exists (n : ℕ) (hn : 6^7 ≤ n) :
    ∃ s : ℕ, 6 ≤ s ∧ s^7 ≤ n ∧ n ≤ 128*s^7 := by
  have ex : ∃ t : ℕ, n < t^7 := by
    refine ⟨n+1, lt_of_lt_of_le (Nat.lt_succ_self n) ?_⟩
    exact Nat.le_self_pow (by decide : 7 ≠ 0) _
  let t := Nat.find ex
  have hnt : n < t^7 := Nat.find_spec ex
  have ht : 6 < t := by
    by_contra! hle
    exact hnt.not_ge ((Nat.pow_le_pow_left hle 7).trans hn)
  let s := t - 1
  have hs : 6 ≤ s := by omega
  have hst : s < t := by omega
  refine ⟨s, hs, not_lt.mp (Nat.find_min ex hst), ?_⟩
  calc
    _ ≤ t^7 := hnt.le
    _ ≤ (2*s)^7 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

/-- In a proper design of order n ≥ 6^7, if a fixed pair lies with every
third point in some proper closed set, then n^5 ≤ (168 M)^7. -/
theorem trapped_power (h : H.IsPairwiseBalancedDesign) (hc : Cap H M)
    (hp : ∀ B ∈ H, B.card < Fintype.card V)
    (hxy : x ≠ y) (hall : ∀ z, Trapped H x y z)
    (hn : 6^7 ≤ Fintype.card V) :
    (Fintype.card V)^5 ≤ (168*M)^7 := by
  let n := Fintype.card V
  obtain ⟨s, hs, hsn, hns⟩ := scale_exists n hn
  have hs2 : 36 ≤ s^2 := Nat.pow_le_pow_left hs 2
  have hs3 : 216 ≤ s^3 := Nat.pow_le_pow_left hs 3
  have aux : n ≤ 168*M*s^2 := by
    by_cases hM : M ≤ s^5
    · have hsmall : 2*M < n := calc
        _ ≤ 2*s^5 := Nat.mul_le_mul_left _ hM
        _ < s^5*s^2 := by
          rw [mul_comm 2]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = s^7 := by ring
        _ ≤ n := hsn
      have budget : 2*M*(4*s^3)^3 + 2*n^2 ≤ 96*s^4*n*(4*s^3) := by
        calc
          _ ≤ 2*s^5*(4*s^3)^3 + 2*n*(128*s^7) := by
            rw [sq, ← mul_assoc 2 n n]
            gcongr
          _ = 128*s^7*s^7 + 256*n*s^7 := by ring
          _ ≤ 128*n*s^7 + 256*n*s^7 := by gcongr
          _ = _ := by ring
      have bound : n ≤ 96*s^4 + 6*M*(14*s^2) := by
        apply trapped_bound h hc hp hxy hall hsmall (R := 4*s^3) _ _ _ budget
        · positivity
        · omega
        · nlinarith [show 0 ≤ s^4 by positivity]
      have h96 : 2*(96*s^4) ≤ n := calc
        _ = 192*s^4 := by ring
        _ ≤ s^3*s^4 := Nat.mul_le_mul_right _ (by omega)
        _ = s^7 := by ring
        _ ≤ n := hsn
      nlinarith
    · calc
        _ ≤ 128*s^7 := hns
        _ = 128*s^5*s^2 := by ring
        _ ≤ 168*M*s^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (by omega))
  change n^5 ≤ (168*M)^7
  have hn' : 0 < n := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  calc
    _ = n^7 := by ring
    _ ≤ (168*M*s^2)^7 := Nat.pow_le_pow_left aux _
    _ = (168*M)^7 * (s^7)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsn _)

end Obstruction

/-!
Comparison with the real-valued multiplicity cap in the upstream statement.
-/

section Necessity
open Finset Filter

/-- At every sufficiently large order, every candidate for the fixed cap has
a generating extension of *each* pair. -/
theorem eventual_generation (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
      (∀ e ∈ H, e.card < n) → (∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
      ∀ x y : Fin n, x ≠ y → ∃ z, ¬ Trapped H x y z := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((168*C)^14)
  filter_upwards [eventually_ge_atTop (6^7 : ℕ), eventually_ge_atTop N] with n hn hnN
  intro H h hp hm x y hxy
  by_contra! hbad
  let M := ⌊C * Real.sqrt n⌋₊
  have hM : Cap H M := fun t => Nat.le_floor (hm t)
  have he : n^5 ≤ (168*M)^7 := by
    simpa using trapped_power h hM (by simpa using hp) hxy hbad (by simpa using hn)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (M : ℝ) ≤ C * Real.sqrt n := Nat.floor_le (by positivity)
  have h2 : (n : ℝ)^5 ≤ (168*(M : ℝ))^7 := by exact_mod_cast he
  have hN' : (168*C)^14 < (n : ℝ)^3 := calc
    _ < (N : ℝ) := hN
    _ ≤ (n : ℝ) := by exact_mod_cast hnN
    _ ≤ _ := by exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) n)
  have heq : (Real.sqrt n)^2 = n := Real.sq_sqrt hpos.le
  apply lt_irrefl ((n : ℝ)^10)
  calc
    _ = ((n : ℝ)^5)^2 := by ring
    _ ≤ ((168*(M : ℝ))^7)^2 := by gcongr
    _ ≤ ((168*(C * Real.sqrt n))^7)^2 := by gcongr
    _ = (168*C)^14 * ((Real.sqrt n)^2)^7 := by ring
    _ = (168*C)^14 * (n : ℝ)^7 := by rw [heq]
    _ < (n : ℝ)^3 * (n : ℝ)^7 := mul_lt_mul_of_pos_right hN' (by positivity)
    _ = (n : ℝ)^10 := by ring

end Necessity

/-!
Projecting groups to master points. Each block projects either to a point or
injectively into one master block. Empty groups are permitted, provided that
the active points are not all on one master block.
-/

section Projection
open Filter Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V]
  {H : Finset (Finset V)} {J : Finset (Finset W)} {f : V → W} {x y : V}

structure Projection (H : Finset (Finset V)) (J : Finset (Finset W)) (f : V → W) : Prop where
  master : J.IsPairwiseBalancedDesign
  active : ∃ v w, f v ≠ f w
  nondegenerate : ∀ A ∈ J, ∃ v, f v ∉ A
  supported : ∀ B ∈ H, (∀ a ∈ B, ∀ b ∈ B, f a = f b) ∨
    (Set.InjOn f (B : Set V) ∧ ∃ A ∈ J, ∀ v ∈ B, f v ∈ A)

omit [DecidableEq V] in
theorem Projection.traps (p : Projection H J f)
    (hxy : f x = f y) (z : V) : Trapped H x y z := by
  classical
  have ex : ∃ A ∈ J, f x ∈ A ∧ f z ∈ A := by
    by_cases hz : f x = f z
    · obtain ⟨v, w, hvw⟩ := p.active
      have aux : ∃ v, f x ≠ f v := by
        by_cases he : f x = f v
        · exact ⟨w, he.symm ▸ hvw⟩
        · exact ⟨v, he⟩
      obtain ⟨v, hv⟩ := aux
      obtain ⟨A, ha, hx, -⟩ := line p.master hv
      exact ⟨A, ha, hx, hz ▸ hx⟩
    · exact line p.master hz
  obtain ⟨A, ha, hx, hz⟩ := ex
  let S := univ.filter (fun v => f v ∈ A)
  have mem : ∀ v, v ∈ S ↔ f v ∈ A := fun v => by simp [S]
  have hs : Closed H S := by
    intro B hb a b hne hsa hsb hab hbb v hv
    have hfa := (mem a).mp hsa
    have hfb := (mem b).mp hsb
    apply (mem v).mpr
    rcases p.supported B hb with hconst|⟨hinj, A', ha', hmap⟩
    · rw [hconst v hv a hab]
      exact hfa
    · have hne' : f a ≠ f b := fun he => hne (hinj hab hbb he)
      have e := line_unique p.master ha ha' hne' hfa hfb (hmap a hab) (hmap b hbb)
      exact e.symm ▸ hmap v hv
  obtain ⟨v, hv⟩ := p.nondegenerate A ha
  have hlt : S ⊂ (univ : Finset V) := by
    exact ⟨subset_univ S, fun hsub => hv ((mem v).mp (hsub (mem_univ v)))⟩
  exact ⟨S, hs, by simpa using card_lt_card hlt, (mem x).mpr hx,
    (mem y).mpr (hxy ▸ hx), (mem z).mpr hz⟩

/-- A noninjective projection forces an explicit power lower bound. -/
theorem projection_power (p : Projection H J f) (h : H.IsPairwiseBalancedDesign)
    (hp : ∀ B ∈ H, B.card < Fintype.card V) {M : ℕ} (hc : Cap H M)
    (hxy : x ≠ y) (hf : f x = f y) (hn : 6^7 ≤ Fintype.card V) :
    (Fintype.card V)^5 ≤ (168*M)^7 :=
  trapped_power h hc hp hxy (p.traps hf) hn

/-- At the upstream multiplicity scale, all such projections are eventually
injective, uniformly in the choice of master design and projection. -/
theorem eventual_injective (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign →
      (∀ e ∈ H, e.card < n) → (∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
      ∀ J : Finset (Finset W), ∀ f : Fin n → W, Projection H J f → Function.Injective f := by
  filter_upwards [eventual_generation C hc] with n hn
  intro H h hp hm J f p x y he
  by_contra hne
  obtain ⟨z, hz⟩ := hn H h hp hm x y hne
  exact hz (p.traps he z)

end Projection

/-! Small witnesses for the definitions. -/

section Witnesses
open Finset

theorem all_pairs_design {V : Type*} [Fintype V] :
    ((univ : Finset V).powersetCard 2).IsPairwiseBalancedDesign := by
  constructor
  · intro B hB
    exact (mem_powersetCard.mp hB).2.ge
  · intro S hs
    refine ⟨S, ⟨mem_powersetCard.mpr ⟨subset_univ _, hs⟩, Subset.rfl⟩, ?_⟩
    intro B hB
    exact (eq_of_subset_of_card_le hB.2 ((mem_powersetCard.mp hB.1).2.trans hs.symm).le).symm

theorem all_pairs_closed {V : Type*} [Fintype V] (S : Finset V) :
    Closed ((univ : Finset V).powersetCard 2) S := by
  intro B hb x y hne hxs hys hxb hyb
  classical
  have he : B = {x,y} := line_unique all_pairs_design hb
    (mem_powersetCard.mpr ⟨subset_univ _, by simp [hne]⟩) hne hxb hyb
    (by simp) (by simp)
  rw [he]
  exact insert_subset hxs (singleton_subset_iff.mpr hys)

theorem trapped_example :
    ∃ H : Finset (Finset (Fin 4)), H.IsPairwiseBalancedDesign ∧
      (∀ B ∈ H, B.card < 4) ∧ Cap H 6 ∧ ∀ z, Trapped H 0 1 z := by
  refine ⟨univ.powersetCard 2, all_pairs_design, ?_, ?_, ?_⟩
  · intro B hb
    rw [(mem_powersetCard.mp hb).2]
    decide
  · intro t
    exact (card_filter_le _ _).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)
  · intro z
    refine ⟨{0,1,z}, all_pairs_closed _, ?_, by simp, by simp, by simp⟩
    rw [Fintype.card_fin]
    have h1 := card_insert_le (0 : Fin 4) {1,z}
    have h2 := card_insert_le (1 : Fin 4) {z}
    rw [card_singleton] at h2
    omega

end Witnesses

end PBD734

/-!
For any subfamily F of a design H the degree variance controls the number
of disjoint block pairs exactly. A few points of large degree in H can be
handled separately using blocks incident to just one of these points.
-/

namespace PBD734
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] {H F : Finset (Finset V)} {A M : ℕ}

def star (F : Finset (Finset V)) (x : V) := F.filter fun B => x ∈ B

def deg (F : Finset (Finset V)) (x : V) : ℝ := ((star F x).card : ℝ)

def privateBlocks (H : Finset (Finset V)) (S : Finset V) (x : V) :=
  (star H x).filter fun B => ∀ y ∈ S, y ∈ B → y = x

def cost (B : Finset V) : ℝ := 1 / ((B.card - 1 : ℕ) : ℝ)

theorem private_star {S : Finset V} {x : V} {B : Finset V}
    (hb : B ∈ privateBlocks H S x) : B ∈ H ∧ x ∈ B :=
  mem_filter.mp (mem_filter.mp hb).1

theorem private_disjoint (H : Finset (Finset V)) (S : Finset V) :
    (S : Set V).PairwiseDisjoint (privateBlocks H S) := by
  intro x _ y hy hne
  refine disjoint_left.mpr ?_
  intro B hxB hyB
  have hy' : y ∈ B := (mem_filter.mp (mem_filter.mp hyB).1).2
  exact hne ((mem_filter.mp hxB).2 y hy hy').symm

theorem private_subset (H : Finset (Finset V)) (S : Finset V) :
    S.biUnion (privateBlocks H S) ⊆ H := by
  intro B hb
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp hb
  exact (mem_filter.mp (mem_filter.mp hx).1).1

theorem private_count (h : H.IsPairwiseBalancedDesign) (S : Finset V) (x : V) :
    (star H x).card ≤ (privateBlocks H S x).card + S.card := by
  let L := (star H x).filter fun B => ¬ ∀ y ∈ S, y ∈ B → y = x
  have hc : (privateBlocks H S x).card + L.card = (star H x).card :=
    card_filter_add_card_filter_not _
  have ex : ∀ B ∈ L, ∃ y ∈ S, y ∈ B ∧ y ≠ x := by
    intro B hb
    have he := (mem_filter.mp hb).2
    push Not at he
    exact he
  let _ : Inhabited V := ⟨x⟩
  choose! f hf hfb hne using ex
  have hl : L.card ≤ S.card := by
    apply card_le_card_of_injOn f hf
    intro B hb C hc' e
    obtain ⟨hbH, hxb⟩ := mem_filter.mp (mem_filter.mp hb).1
    obtain ⟨hcH, hxc⟩ := mem_filter.mp (mem_filter.mp hc').1
    exact line_unique h hbH hcH (hne B hb) (hfb B hb) hxb (e.symm ▸ hfb C hc') hxc
  omega

variable [Fintype V]

def exceptional (H : Finset (Finset V)) (A : ℕ) :=
  univ.filter fun x => 2 * A < (star H x).card

theorem exceptional_count (h : H.IsPairwiseBalancedDesign)
    (ha : 0 < A) (hb : H.card ≤ A^2) : (exceptional H A).card < A := by
  by_contra! hbig
  obtain ⟨S, hs, hsA⟩ := exists_subset_card_eq hbig
  have hpos : S.Nonempty := card_pos.mp (by omega)
  have hc : A^2 < H.card := calc
    _ = ∑ _x ∈ S, A := by simp [hsA, sq]
    _ < ∑ x ∈ S, (privateBlocks H S x).card := by
      apply sum_lt_sum_of_nonempty hpos
      intro x hx
      have hh : 2 * A < (star H x).card := (mem_filter.mp (hs hx)).2
      have := private_count h S x
      omega
    _ = (S.biUnion (privateBlocks H S)).card := (card_biUnion (private_disjoint H S)).symm
    _ ≤ _ := card_le_card (private_subset H S)
  exact hc.not_ge hb

theorem private_cost (h : H.IsPairwiseBalancedDesign) (S : Finset V) (x : V) :
    ((privateBlocks H S x).card : ℝ)^2 ≤
      (Fintype.card V : ℝ) * ∑ B ∈ privateBlocks H S x, cost B := by
  let P := privateBlocks H S x
  let w := fun B : Finset V => ((B.card - 1 : ℕ) : ℝ)
  have hp : P ⊆ H := fun _ hb => (private_star hb).1
  have hpos : ∀ B ∈ P, 0 < w B := by
    intro B hb
    have hb' := h.1 B (hp hb)
    unfold w
    exact_mod_cast (show 0 < B.card - 1 by omega)
  have hsum : ∑ B ∈ P, w B ≤ (Fintype.card V : ℝ) := by
    have hbound := pencil_sum h (x := x) (S := univ) P hp (fun B hb =>
      ⟨(private_star hb).2, subset_univ B⟩)
    rw [card_univ] at hbound
    unfold w
    exact_mod_cast hbound
  by_cases hn : P.Nonempty
  · have hs : 0 < ∑ B ∈ P, w B := sum_pos hpos hn
    have hc := (div_le_iff₀ hs).mp (sq_sum_div_le_sum_sq_div P (fun _ => (1:ℝ)) hpos)
    have hcost : 0 ≤ ∑ B ∈ P, cost B := sum_nonneg fun B _ => by unfold cost; positivity
    calc
      _ ≤ (∑ B ∈ P, cost B) * ∑ B ∈ P, w B := by simpa [P, cost, w] using hc
      _ ≤ (∑ B ∈ P, cost B) * Fintype.card V := mul_le_mul_of_nonneg_left hsum hcost
      _ = _ := mul_comm _ _
  · have hz : privateBlocks H S x = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [hz]

theorem exceptional_squares (h : H.IsPairwiseBalancedDesign)
    (ha : 0 < A) (hb : H.card ≤ A^2) :
    ∑ x ∈ exceptional H A, (deg H x)^2 ≤
      4 * (Fintype.card V : ℝ) * ∑ B ∈ H, cost B := by
  let E := exceptional H A
  have he : E.card < A := exceptional_count h ha hb
  calc
    _ ≤ ∑ x ∈ E, 4 * (Fintype.card V : ℝ) * ∑ B ∈ privateBlocks H E x, cost B := by
      apply sum_le_sum
      intro x hx
      have hh : 2 * A < (star H x).card := (mem_filter.mp hx).2
      have hp := private_count h E x
      have hle : deg H x ≤ 2 * ((privateBlocks H E x).card : ℝ) := by
        unfold deg
        exact_mod_cast (show (star H x).card ≤ 2*(privateBlocks H E x).card by omega)
      have hd : 0 ≤ deg H x := by unfold deg; positivity
      have hs := private_cost h E x
      nlinarith
    _ = 4 * (Fintype.card V : ℝ) * ∑ B ∈ E.biUnion (privateBlocks H E), cost B := by
      rw [sum_biUnion (private_disjoint H E), mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (private_subset H E)
      (fun B _ _ => by unfold cost; positivity)) (by positivity)

theorem exchange (F : Finset (Finset V)) (g : Finset V → V → ℝ) :
    ∑ B ∈ F, ∑ x ∈ B, g B x = ∑ x, ∑ B ∈ star F x, g B x := by
  simp only [star, sum_filter]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro B _
  rw [← sum_filter]
  simp

theorem weighted_degree (F : Finset (Finset V)) (g : V → ℝ) :
    ∑ B ∈ F, ∑ x ∈ B, g x = ∑ x, deg F x * g x := by
  rw [exchange F (fun _ x => g x)]
  simp [deg]

omit [Fintype V] in
theorem codegree_one (h : H.IsPairwiseBalancedDesign) {x y : V} (hne : x ≠ y) :
    deg (star H x) y = 1 := by
  obtain ⟨B,hb,hx,hy⟩ := line h hne
  have he : star (star H x) y = {B} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨hb,hx⟩,hy⟩, ?_⟩
    intro C hc
    obtain ⟨hc',hy'⟩ := mem_filter.mp hc
    obtain ⟨hcH,hx'⟩ := mem_filter.mp hc'
    exact line_unique h hcH hb hne hx' hy' hx hy
  simp [deg, he]

theorem centered_gram (h : H.IsPairwiseBalancedDesign) (g : V → ℝ)
    (hg : ∑ x, g x = 0) :
    ∑ B ∈ H, (∑ x ∈ B, g x)^2 = ∑ x, (deg H x - 1) * (g x)^2 := by
  have aux (x : V) : ∑ B ∈ star H x, ∑ y ∈ B, g y = (deg H x - 1) * g x := by
    have same : star (star H x) x = star H x := by ext B; simp [star]
    rw [weighted_degree]
    calc
      _ = ∑ y, (g y + if x = y then (deg H x - 1) * g x else 0) := by
        apply sum_congr rfl
        intro y _
        by_cases he : x = y
        · subst y
          simp only [deg, same, ↓reduceIte]
          ring
        · simp [codegree_one h he, he]
      _ = _ := by simp [sum_add_distrib, hg]
  simp_rw [sq, sum_mul]
  rw [exchange H (fun B x => g x * ∑ y ∈ B, g y)]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, aux]
  ring

theorem normal_variance (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (S : Finset V) (hs : ∀ x ∈ S, deg H x ≤ 2 * A) (c : ℝ)
    (hc : ∑ x ∈ S, (deg F x - c) = 0) :
    ∑ x ∈ S, (deg F x - c)^2 ≤ 2 * (A : ℝ) * F.card := by
  let g := fun x => if x ∈ S then deg F x - c else 0
  let v := ∑ x ∈ S, (deg F x - c)^2
  have hg : ∑ x, g x = 0 := by
    unfold g
    rw [← sum_filter]
    simpa using hc
  have hsq : ∑ x, g x ^ 2 = v := by
    simp [g, ite_pow, v]
  have hid : ∑ B ∈ F, ∑ x ∈ B, g x = v := by
    rw [weighted_degree]
    calc
      _ = ∑ x, ((g x)^2 + c * g x) := by
        apply sum_congr rfl
        intro x _
        unfold g
        split <;> ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hg, hsq]; ring
  have hnorm : (∑ B ∈ F, (∑ x ∈ B, g x)^2) ≤ 2 * (A : ℝ) * v := calc
    _ ≤ ∑ B ∈ H, (∑ x ∈ B, g x)^2 :=
      sum_le_sum_of_subset_of_nonneg hf (fun B _ _ => sq_nonneg _)
    _ = _ := centered_gram h g hg
    _ ≤ ∑ x, 2 * (A : ℝ) * (g x)^2 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ S
      · exact mul_le_mul_of_nonneg_right (by linarith [hs x hx]) (sq_nonneg _)
      · simp [g, hx]
    _ = _ := by rw [← mul_sum, hsq]
  have hcs := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun B => ∑ x ∈ B, g x)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hid] at hcs
  have aux : v^2 ≤ F.card * (2 * (A:ℝ) * v) :=
    hcs.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  change v ≤ _
  by_contra! hbad
  have hv : 0 < v := lt_of_le_of_lt (by positivity) hbad
  nlinarith

def averageDeg (F : Finset (Finset V)) (S : Finset V) : ℝ :=
  (∑ x ∈ S, deg F x) / S.card

omit [Fintype V] in
theorem center_sum (F : Finset (Finset V)) (S : Finset V) :
    ∑ x ∈ S, (deg F x - averageDeg F S) = 0 := by
  by_cases hn : S.Nonempty
  · have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, averageDeg, mul_div_cancel₀ _ hs, sub_self]
  · simp [not_nonempty_iff_eq_empty.mp hn]

omit [Fintype V] in
theorem center_le (F : Finset (Finset V)) (S : Finset V) (c : ℝ) :
    ∑ x ∈ S, (deg F x - averageDeg F S)^2 ≤ ∑ x ∈ S, (deg F x - c)^2 := by
  let d := averageDeg F S - c
  calc
    _ = ∑ x ∈ S, ((deg F x - averageDeg F S)^2 + (2*d)*(deg F x - averageDeg F S)) := by
      rw [sum_add_distrib, ← mul_sum, center_sum, mul_zero, add_zero]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      unfold d
      nlinarith [sq_nonneg (averageDeg F S - c)]

omit [Fintype V] in
theorem degree_mono (hf : F ⊆ H) (x : V) : deg F x ≤ deg H x := by
  have he : star F x ⊆ star H x := by
    intro B hb
    exact mem_filter.mpr ⟨hf (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  unfold deg
  exact_mod_cast card_le_card he

theorem ordinary_bound (H : Finset (Finset V)) (A : ℕ) {x : V} (hx : x ∈ (exceptional H A)ᶜ) :
    deg H x ≤ 2 * A := by
  have ht : (star H x).card ≤ 2*A := by
    by_contra! hlt
    exact (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, hlt⟩)
  unfold deg
  exact_mod_cast ht

/-- Uniform in the subfamily F. Only H has to cover all pairs. -/
theorem subfamily_variance (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (ha : 0 < A) (hb : H.card ≤ A^2) :
    ∑ x, (deg F x - averageDeg F univ)^2 ≤
      2 * (A : ℝ) * F.card + 4 * (Fintype.card V : ℝ) * ∑ B ∈ H, cost B := by
  let E := exceptional H A
  let c := averageDeg F Eᶜ
  have hnorm : ∀ x ∈ Eᶜ, deg H x ≤ 2 * A := fun _ hx => ordinary_bound H A hx
  have hc : 0 ≤ c := by
    exact div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hc' : c ≤ 2*A := by
    by_cases hn : Eᶜ.Nonempty
    · have hp : (0 : ℝ) < Eᶜ.card := by exact_mod_cast card_pos.mpr hn
      apply (div_le_iff₀ hp).mpr
      calc
        _ ≤ ∑ _x ∈ Eᶜ, 2 * (A : ℝ) :=
          sum_le_sum fun x hx => (degree_mono hf x).trans (hnorm x hx)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    · simp [c, averageDeg, not_nonempty_iff_eq_empty.mp hn]
  have high : ∑ x ∈ E, (deg F x - c)^2 ≤ ∑ x ∈ E, (deg H x)^2 := by
    apply sum_le_sum
    intro x hx
    have he : 2 * A < (star H x).card := (mem_filter.mp hx).2
    have he' : 2 * (A : ℝ) < deg H x := by unfold deg; exact_mod_cast he
    have h0 : 0 ≤ deg F x := by unfold deg; positivity
    have h1 := degree_mono hf x
    nlinarith [mul_nonneg (show 0 ≤ deg H x - (deg F x - c) by linarith)
      (show 0 ≤ deg H x + (deg F x - c) by linarith)]
  apply (center_le F univ c).trans
  rw [← sum_add_sum_compl E, add_comm (∑ x ∈ E, (deg F x - c)^2)]
  exact add_le_add (normal_variance h hf Eᶜ hnorm c (center_sum F Eᶜ))
    (high.trans (exceptional_squares h ha hb))

omit [DecidableEq V] in
theorem cost_bound (h : H.IsPairwiseBalancedDesign) (hc : Cap H M) :
    ∑ B ∈ H, cost B ≤ (M : ℝ) * ∑ j ∈ Icc 1 (Fintype.card V), (1 : ℝ) / j := by
  have hh : ∀ B ∈ H, B.card - 1 ∈ Icc 1 (Fintype.card V) := by
    intro B hb
    have := h.1 B hb
    have := card_le_univ B
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← sum_fiberwise_of_maps_to (g := fun B => B.card-1) hh cost, mul_sum]
  apply sum_le_sum
  intro j hj
  let F := H.filter (fun B => B.card-1 = j)
  have hc' : F.card ≤ M := by
    apply le_trans _ (hc (j+1))
    apply card_le_card
    intro B hb
    obtain ⟨hb, he⟩ := mem_filter.mp hb
    have := h.1 B hb
    exact mem_filter.mpr ⟨hb, by omega⟩
  calc
    _ = ∑ _B ∈ F, (1 : ℝ) / j := by
      refine sum_congr rfl fun B hb => ?_
      unfold cost
      rw [(mem_filter.mp hb).2]
    _ = (F.card : ℝ) * (1 / (j : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)

def incidences (F : Finset (Finset V)) : ℝ := ∑ B ∈ F, (B.card : ℝ)

def disjointPairs (F G : Finset (Finset V)) : ℝ :=
  ∑ B ∈ F, ∑ C ∈ G, if B ∩ C = ∅ then (1:ℝ) else 0

theorem degree_sum (F : Finset (Finset V)) : ∑ x, deg F x = incidences F := by
  simpa [incidences] using (weighted_degree F (fun _ => 1)).symm

theorem degree_prod (F G : Finset (Finset V)) :
    ∑ x, deg F x * deg G x = ∑ B ∈ F, ∑ C ∈ G, ((B ∩ C).card : ℝ) := by
  rw [← weighted_degree]
  refine sum_congr rfl fun B _ => ?_
  have hcnt (x : V) : deg G x = ∑ C ∈ G, if x ∈ C then (1 : ℝ) else 0 :=
    (sum_boole _ _).symm
  simp_rw [hcnt]
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  rw [sum_boole]
  have he : B.filter (fun x => x ∈ C) = B ∩ C := by ext x; simp
  rw [he]

omit [Fintype V] in
theorem block_inter (h : H.IsPairwiseBalancedDesign) {B C : Finset V}
    (hb : B ∈ H) (hc : C ∈ H) :
    ((B ∩ C).card : ℝ) = 1 + (if B = C then (B.card : ℝ)-1 else 0)
      - (if B ∩ C = ∅ then 1 else 0) := by
  by_cases he : B = C
  · subst C
    have hne : B ≠ ∅ := by
      have hh := h.1 B hb
      exact nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    simp [hne]
  have hle : (B ∩ C).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    by_contra hne
    obtain ⟨hxb, hxc⟩ := mem_inter.mp hx
    obtain ⟨hyb, hyc⟩ := mem_inter.mp hy
    exact he (line_unique h hb hc hne hxb hyb hxc hyc)
  by_cases hz : B ∩ C = ∅
  · simp [he, hz]
  · have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    have h1 : (B ∩ C).card = 1 := by omega
    simp [he, hz, h1]

theorem degree_square (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H) :
    ∑ x, (deg F x)^2 =
      (F.card : ℝ)^2 + incidences F - F.card - disjointPairs F F := by
  simp_rw [sq]
  rw [degree_prod]
  calc
    _ = ∑ B ∈ F, ((F.card : ℝ) + ((B.card : ℝ) - 1) -
      ∑ C ∈ F, (if B ∩ C = ∅ then (1:ℝ) else 0)) := by
      refine sum_congr rfl fun B hb => ?_
      calc
        _ = ∑ C ∈ F, ((1 : ℝ) + (if B = C then (B.card : ℝ)-1 else 0) -
            (if B ∩ C = ∅ then 1 else 0)) :=
          sum_congr rfl fun C hc => block_inter h (hf hb) (hf hc)
        _ = _ := by simp [sum_sub_distrib, sum_add_distrib, hb]
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        incidences, disjointPairs]
      ring

theorem degree_variance_identity (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H) :
    ∑ x, (deg F x - averageDeg F univ)^2 =
      (F.card : ℝ)^2 + incidences F - F.card - disjointPairs F F -
      (incidences F)^2 / (Fintype.card V : ℝ) := by
  let c := averageDeg F univ
  have he : (Fintype.card V : ℝ)*c = incidences F := by
    have hh := center_sum F univ
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, degree_sum] at hh
    exact (sub_eq_zero.mp hh).symm
  have he' : (incidences F)^2 / Fintype.card V = incidences F * c := by
    rw [sq, mul_div_assoc]
    simp [c, averageDeg, degree_sum]
  calc
    _ = ∑ x, ((deg F x)^2 - deg F x * (2*c) + c^2) := by
      refine sum_congr rfl fun x _ => ?_
      unfold c
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, degree_square h hf, ← sum_mul, degree_sum,
        sum_const, card_univ, nsmul_eq_mul, he']
      rw [sq c, ← mul_assoc (Fintype.card V : ℝ), he]
      ring

theorem disjoint_discrepancy (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (ha : 0 < A) (hb : H.card ≤ A^2) (hc : Cap H M) :
    (F.card : ℝ)^2 + incidences F - F.card - disjointPairs F F -
      (incidences F)^2 / (Fintype.card V : ℝ) ≤
      2 * (A : ℝ) * F.card + 4 * (Fintype.card V : ℝ) *
        ((M : ℝ) * ∑ j ∈ Icc 1 (Fintype.card V), (1 : ℝ)/j) := by
  rw [← degree_variance_identity h hf]
  exact (subfamily_variance h hf ha hb).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cost_bound h hc) (by positivity)))

omit [Fintype V] in
theorem disjoint_nonneg (F G : Finset (Finset V)) : 0 ≤ disjointPairs F G := by
  apply sum_nonneg
  intro B _
  apply sum_nonneg
  intro C _
  split <;> norm_num

theorem degree_prod_lower (F G : Finset (Finset V)) :
    (F.card : ℝ) * G.card - disjointPairs F G ≤ ∑ x, deg F x * deg G x := by
  rw [degree_prod]
  calc
    _ = ∑ B ∈ F, ∑ C ∈ G, ((1 : ℝ) - if B ∩ C = ∅ then 1 else 0) := by
      simp [disjointPairs, sum_sub_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun B _ => sum_le_sum fun C _ => ?_
      split
      · simp
      · rename_i hne
        have hpos : 1 ≤ (B ∩ C).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
        simpa using (show (1 : ℝ) ≤ (B ∩ C).card by exact_mod_cast hpos)

/-- Missing intersections between two equally large subfamilies. -/
theorem signed_incidence (h : H.IsPairwiseBalancedDesign) {G : Finset (Finset V)}
    (hf : F ⊆ H) (hg : G ⊆ H) (he : F.card = G.card) :
    (incidences F - incidences G)^2 ≤ (Fintype.card V : ℝ) *
      (incidences F + incidences G - 2*F.card + 2 * disjointPairs F G) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1:ℝ))
    (fun x => deg F x - deg G x)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    sum_sub_distrib, degree_sum] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ = ∑ x, ((deg F x)^2 + (deg G x)^2 - 2*(deg F x*deg G x)) := by
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, degree_square h hf, degree_square h hg, he]
      have hfg := degree_prod_lower F G
      rw [he] at hfg
      nlinarith [disjoint_nonneg F F, disjoint_nonneg G G]

theorem separated_sizes (h : H.IsPairwiseBalancedDesign) {G : Finset (Finset V)}
    (hf : F ⊆ H) (hg : G ⊆ H) (he : F.card = G.card)
    (a t : ℕ) (hlo : ∀ B ∈ G, B.card ≤ a) (hhi : ∀ B ∈ F, a+t ≤ B.card) :
    ((F.card : ℝ) * t)^2 ≤ (Fintype.card V : ℝ) *
      (incidences F + incidences G - 2*F.card + 2 * disjointPairs F G) := by
  have hl : incidences G ≤ (G.card : ℝ) * a := calc
    _ ≤ ∑ _B ∈ G, (a : ℝ) := sum_le_sum fun B hb => by exact_mod_cast hlo B hb
    _ = _ := by simp
  have hh : (F.card : ℝ) * ((a : ℝ) + t) ≤ incidences F := calc
    _ = ∑ _B ∈ F, ((a : ℝ) + t) := by simp [mul_add]
    _ ≤ _ := sum_le_sum fun B hb => by exact_mod_cast hhi B hb
  rw [← he] at hl
  have hgap : (F.card : ℝ) * t ≤ incidences F - incidences G := by nlinarith
  exact (pow_le_pow_left₀ (by positivity) hgap 2).trans (signed_incidence h hf hg he)

omit [Fintype V] in
theorem disjoint_mono {P Q : Finset (Finset V)} (hp : P ⊆ F) (hq : Q ⊆ F) :
    disjointPairs P Q ≤ disjointPairs F F := by
  let f := fun B C : Finset V => if B ∩ C = ∅ then (1:ℝ) else 0
  have hn : ∀ B C, 0 ≤ f B C := by intro B C; unfold f; split <;> norm_num
  calc
    _ ≤ ∑ B ∈ P, ∑ C ∈ F, f B C :=
      sum_le_sum fun B _ => sum_le_sum_of_subset_of_nonneg hq (fun C _ _ => hn B C)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hp (fun B _ _ => sum_nonneg fun C _ => hn B C)

theorem split_sizes (hf : F ⊆ H) (hc : Cap H M) {r t : ℕ}
    (hr : 0 < r) (hsize : 2*r + t*M ≤ F.card) :
    ∃ (P Q : Finset (Finset V)) (a : ℕ), P ⊆ F ∧ Q ⊆ F ∧ P.card = r ∧ Q.card = r ∧
      (∀ B ∈ Q, B.card ≤ a) ∧ (∀ B ∈ P, a+t ≤ B.card) := by
  let low := fun a => F.filter (fun B => B.card ≤ a)
  have ex : ∃ a : ℕ, r ≤ (low a).card := by
    refine ⟨Fintype.card V, ?_⟩
    have e : low (Fintype.card V) = F := filter_true_of_mem fun B _ => card_le_univ B
    rw [e]
    omega
  let a := Nat.find ex
  have ha : r ≤ (low a).card := Nat.find_spec ex
  let small := F.filter fun B => B.card < a
  have hs : small.card < r := by
    by_cases hz : a = 0
    · simpa [small, hz] using hr
    · have hnot : ¬ r ≤ (low (a-1)).card := Nat.find_min ex (show a-1 < a by omega)
      have same : small = low (a-1) := by
        ext B
        have hiff : B.card < a ↔ B.card ≤ a-1 := by omega
        simp only [low, small, mem_filter, hiff]
      rw [same]
      omega
  let middle := H.filter fun B => B.card ∈ Ico a (a+t)
  have hm : middle.card ≤ t*M := by
    simpa [middle] using cap_interval hc (Ico a (a+t))
  let high := F.filter fun B => a+t ≤ B.card
  have cover : F ⊆ small ∪ middle ∪ high := by
    intro B hb
    by_cases hl : B.card < a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb, hl⟩))
    by_cases hu : B.card < a+t
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hf hb, mem_Ico.mpr ⟨not_lt.mp hl, hu⟩⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hb, not_lt.mp hu⟩)
  have hn : r ≤ high.card := by
    have h1 := (card_le_card cover).trans (card_union_le _ _)
    have h2 := card_union_le small middle
    omega
  obtain ⟨P, hp, hpr⟩ := exists_subset_card_eq hn
  obtain ⟨Q, hq, hqr⟩ := exists_subset_card_eq ha
  exact ⟨P, Q, a, hp.trans (filter_subset _ _), hq.trans (filter_subset _ _), hpr, hqr,
    fun _ hb => (mem_filter.mp (hq hb)).2, fun _ hb => (mem_filter.mp (hp hb)).2⟩

omit [Fintype V] in
/-- Counting both orientations of a cross pair gives the full factor of two. -/
theorem disjoint_cross {P Q : Finset (Finset V)} (hp : P ⊆ F) (hq : Q ⊆ F)
    (hd : Disjoint P Q) : 2 * disjointPairs P Q ≤ disjointPairs F F := by
  have he : disjointPairs Q P = disjointPairs P Q := by
    unfold disjointPairs
    rw [sum_comm]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => by rw [inter_comm]
  have hsum : disjointPairs (P ∪ Q) (P ∪ Q) = disjointPairs P P + disjointPairs P Q +
      (disjointPairs Q P + disjointPairs Q Q) := by
    unfold disjointPairs
    simp_rw [sum_union hd, sum_add_distrib]
  apply le_trans _ (disjoint_mono (union_subset hp hq) (union_subset hp hq))
  rw [hsum, he]
  linarith [disjoint_nonneg P P, disjoint_nonneg Q Q]

theorem hereditary_sharp (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H) (hc : Cap H M)
    {r t : ℕ} (hr : 0 < r) (ht : 0 < t) (hsize : 2*r + t*M ≤ F.card) :
    ((r : ℝ) * t)^2 ≤ (Fintype.card V : ℝ) * (incidences F - 2*r + disjointPairs F F) := by
  obtain ⟨P,Q,a,hp,hq,hpr,hqr,hl,hh⟩ := split_sizes hf hc hr hsize
  have dis : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    intro B hb hB
    have := hh B hb
    have := hl B hB
    omega
  have hinc : incidences P + incidences Q ≤ incidences F := by
    unfold incidences
    rw [← sum_union dis]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hp hq) (fun _ _ _ => Nat.cast_nonneg _)
  have hbound := separated_sizes h (hp.trans hf) (hq.trans hf) (hpr.trans hqr.symm) a t hl hh
  rw [hpr] at hbound
  apply hbound.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [disjoint_cross hp hq dis]

/-- Applies to every subfamily of a pairwise balanced design. -/
theorem hereditary_disjoint (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H) (hc : Cap H M)
    {r t : ℕ} (hr : 0 < r) (ht : 0 < t) (hsize : 2*r + t*M ≤ F.card) :
    ((r : ℝ) * t)^2 ≤ (Fintype.card V : ℝ) * (incidences F + 2 * disjointPairs F F) := by
  apply (hereditary_sharp h hf hc hr ht hsize).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [disjoint_nonneg F F, show 0 ≤ (r : ℝ) from Nat.cast_nonneg _]

/-- A nonincidence proof of the de Bruijn–Erdős lower bound. -/
theorem point_count_le_blocks (h : H.IsPairwiseBalancedDesign)
    (hp : ∀ B ∈ H, B.card < Fintype.card V) (hn : 1 < Fintype.card V) :
    Fintype.card V ≤ H.card := by
  by_contra! hsmall
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  let n := (Fintype.card V : ℝ)
  let w := fun B : Finset V => (B.card : ℝ) / (n - B.card)
  let v := fun x => deg H x / (n - deg H x)
  have hd (x : V) : deg H x < n := by
    have hz : (star H x).card ≤ H.card := card_filter_le _ _
    unfold deg n
    exact_mod_cast hz.trans_lt hsmall
  have pos (x : V) : 0 < deg H x := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨B,hb,hx,-⟩ := line h hy.symm
    have hz : 0 < (star H x).card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hb,hx⟩⟩
    unfold deg
    exact_mod_cast hz
  have left (B : Finset V) (hb : B ∈ H) : ∑ x ∈ Bᶜ, w B = B.card := by
    have hl : (B.card : ℝ) < n := by unfold n; exact_mod_cast hp B hb
    rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (hp B hb).le]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr hl.ne')
  have right (x : V) : ∑ B ∈ H.filter (fun B => x ∉ B), v x < deg H x := by
    let W := H.filter (fun B => x ∉ B)
    have he : (star H x).card + W.card = H.card := card_filter_add_card_filter_not _
    have hl : (W.card : ℝ) < n - deg H x := by
      rw [lt_sub_iff_add_lt]
      unfold deg n
      exact_mod_cast (show W.card + (star H x).card < Fintype.card V by omega)
    rw [sum_const, nsmul_eq_mul]
    change (W.card : ℝ) * (deg H x / (n - deg H x)) < _
    rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr (hd x)), mul_comm]
    exact mul_lt_mul_of_pos_left hl (pos x)
  have he : incidences H < incidences H := calc
    _ = ∑ B ∈ H, ∑ x ∈ Bᶜ, w B := sum_congr rfl fun B hb => (left B hb).symm
    _ ≤ ∑ B ∈ H, ∑ x ∈ Bᶜ, v x := by
      apply sum_le_sum
      intro B hb
      apply sum_le_sum
      intro x hx
      have hl : (B.card : ℝ) < n := by unfold n; exact_mod_cast hp B hb
      have hle : (B.card : ℝ) ≤ deg H x := by
        have huni : Closed H (univ : Finset V) :=
          fun _ _ _ _ _ _ _ _ _ => subset_univ _
        have hh := pencil_lower h huni hb (subset_univ B) (mem_univ x) (mem_compl.mp hx)
        have hnat : B.card ≤ (star H x).card := by simpa [star] using hh
        unfold deg
        exact_mod_cast hnat
      apply (div_le_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr (hd x))).mpr
      nlinarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ n from Nat.cast_nonneg _)]
    _ = ∑ x, ∑ B ∈ H.filter (fun B => x ∉ B), v x := by
      simp only [sum_filter]
      rw [sum_comm (s := univ)]
      refine sum_congr rfl fun B _ => ?_
      rw [← sum_filter]
      have he : univ.filter (fun x => x ∉ B) = Bᶜ := by ext x; simp
      rw [he]
    _ < ∑ x, deg H x := sum_lt_sum_of_nonempty univ_nonempty (fun x _ => right x)
    _ = _ := degree_sum H
  exact he.false

/-! ### Four-line configurations based at two intersecting blocks -/

variable {U W : Finset V} {o : V} {p q : V × V}

def cells (U W : Finset V) (o : V) := (U.erase o) ×ˢ (W.erase o)

def joinBlock (H : Finset (Finset V)) (p : V × V) : Finset V :=
  if he : ∃ B ∈ H, p.1 ∈ B ∧ p.2 ∈ B then Classical.choose he else ∅

def joins (H : Finset (Finset V)) (U W : Finset V) (o : V) :=
  (cells U W o).image (joinBlock H)

structure Axes (H : Finset (Finset V)) (U W : Finset V) (o : V) : Prop where
  left : U ∈ H
  right : W ∈ H
  diff : U ≠ W
  originL : o ∈ U
  originR : o ∈ W

omit [Fintype V] in
theorem join_spec (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (hp : p ∈ cells U W o) :
    joinBlock H p ∈ H ∧ p.1 ∈ joinBlock H p ∧ p.2 ∈ joinBlock H p ∧
    (∀ z ∈ joinBlock H p, z ∈ U → z = p.1) ∧ (∀ z ∈ joinBlock H p, z ∈ W → z = p.2) := by
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  obtain ⟨hx,hxl⟩ := mem_erase.mp hl
  obtain ⟨hy,hyr⟩ := mem_erase.mp hr
  have hxr : p.1 ∉ W :=
    fun ht => ax.diff (line_unique h ax.left ax.right hx hxl ax.originL ht ax.originR)
  have hyl : p.2 ∉ U :=
    fun ht => ax.diff (line_unique h ax.left ax.right hy ht ax.originL hyr ax.originR)
  have he := line h (show p.1 ≠ p.2 from fun e => hxr (e.symm ▸ hyr))
  unfold joinBlock
  rw [dite_eq_left he]
  obtain ⟨hb,hl',hr'⟩ := Classical.choose_spec he
  refine ⟨hb,hl',hr',?_,?_⟩
  · intro z hz hzu
    by_contra hne
    exact hyl ((line_unique h hb ax.left hne hz hl' hzu hxl) ▸ hr')
  · intro z hz hzw
    by_contra hne
    exact hxr ((line_unique h hb ax.right hne hz hr' hzw hyr) ▸ hl')

omit [Fintype V] in
theorem joins_subset (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o) :
    joins H U W o ⊆ H := by
  intro L hl
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
  exact (join_spec h ax hp).1

omit [Fintype V] in
theorem joins_inj (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o) :
    Set.InjOn (joinBlock H) (cells U W o) := by
  intro p hp q hq he
  obtain ⟨-,hx,hy,-⟩ := join_spec h ax hp
  obtain ⟨-,-,-,hl,hr⟩ := join_spec h ax hq
  rw [he] at hx hy
  exact Prod.ext (hl _ hx (mem_erase.mp (mem_product.mp hp).1).2)
    (hr _ hy (mem_erase.mp (mem_product.mp hp).2).2)

omit [Fintype V] in
theorem joins_card (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o) :
    (joins H U W o).card = (U.card - 1) * (W.card - 1) := by
  rw [joins, card_image_of_injOn (joins_inj h ax), cells, card_product,
      card_erase_of_mem ax.originL, card_erase_of_mem ax.originR]

def eligible (p q : V × V) := p.1 ≠ q.1 ∧ p.2 ≠ q.2

instance eligibleDec (p q : V × V) : Decidable (eligible p q) := by
  unfold eligible
  infer_instance

omit [Fintype V] in
theorem disjoint_eligible (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (hp : p ∈ cells U W o) (hq : q ∈ cells U W o)
    (hd : joinBlock H p ∩ joinBlock H q = ∅) : eligible p q := by
  obtain ⟨-,hx,hy,-⟩ := join_spec h ax hp
  obtain ⟨-,hx',hy',-⟩ := join_spec h ax hq
  have hn := disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hd)
  exact ⟨fun e => hn hx (e.symm ▸ hx'), fun e => hn hy (e.symm ▸ hy')⟩

omit [Fintype V] in
theorem sixth_point (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (hp : p ∈ cells U W o) (hq : q ∈ cells U W o) (he : eligible p q)
    {z : V} (hz : z ∈ joinBlock H p ∩ joinBlock H q) : z ∉ U ∪ W := by
  obtain ⟨-,-,-,hl,hr⟩ := join_spec h ax hp
  obtain ⟨-,-,-,hl',hr'⟩ := join_spec h ax hq
  obtain ⟨ha,hb⟩ := mem_inter.mp hz
  intro hu
  rcases mem_union.mp hu with hm | hm
  · exact he.1 ((hl _ ha hm).symm.trans (hl' _ hb hm))
  · exact he.2 ((hr _ ha hm).symm.trans (hr' _ hb hm))

def paschMiss (H : Finset (Finset V)) (U W : Finset V) (o : V) : ℝ :=
  ∑ p ∈ cells U W o, ∑ q ∈ cells U W o,
    if eligible p q ∧ joinBlock H p ∩ joinBlock H q = ∅ then (1:ℝ) else 0

def paschCount (H : Finset (Finset V)) (U W : Finset V) (o : V) : ℝ :=
  ∑ p ∈ cells U W o, ∑ q ∈ cells U W o,
    if eligible p q ∧ joinBlock H p ∩ joinBlock H q ≠ ∅ then (1:ℝ) else 0

omit [Fintype V] in
theorem pasch_miss_eq (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o) :
    paschMiss H U W o = disjointPairs (joins H U W o) (joins H U W o) := by
  rw [paschMiss, disjointPairs, joins, sum_image (joins_inj h ax)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_image (joins_inj h ax)]
  refine sum_congr rfl fun q hq => ?_
  by_cases hd : joinBlock H p ∩ joinBlock H q = ∅
  · rw [ite_eq_left ⟨disjoint_eligible h ax hp hq hd,hd⟩, ite_eq_left hd]
  · rw [ite_eq_right (fun e => hd e.2), ite_eq_right hd]

omit [Fintype V] in
theorem eligible_count (ax : Axes H U W o) (hp : p ∈ cells U W o) :
    ∑ q ∈ cells U W o, (if eligible p q then (1:ℝ) else 0) =
      ((U.card - 2 : ℕ) : ℝ) * ((W.card - 2 : ℕ) : ℝ) := by
  have he : (cells U W o).filter (eligible p) =
      ((U.erase o).erase p.1) ×ˢ ((W.erase o).erase p.2) := by
    ext q
    simp only [cells, mem_filter, mem_product, eligible, mem_erase]
    grind
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, card_product,
      card_erase_of_mem (mem_product.mp hp).1, card_erase_of_mem (mem_product.mp hp).2,
      card_erase_of_mem ax.originL, card_erase_of_mem ax.originR, Nat.cast_mul]
  simp [Nat.sub_sub]

omit [Fintype V] in
theorem pasch_total (ax : Axes H U W o) :
    paschCount H U W o + paschMiss H U W o =
      ((U.card - 1 : ℕ) : ℝ) * ((W.card - 1 : ℕ) : ℝ) *
      (((U.card - 2 : ℕ) : ℝ) * ((W.card - 2 : ℕ) : ℝ)) := by
  rw [paschCount, paschMiss, ← sum_add_distrib]
  calc
    _ = ∑ _p ∈ cells U W o, ((U.card - 2 : ℕ) : ℝ) * ((W.card - 2 : ℕ) : ℝ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_add_distrib, ← eligible_count ax hp]
      refine sum_congr rfl fun q _ => ?_
      by_cases he : eligible p q <;> by_cases hd : joinBlock H p ∩ joinBlock H q = ∅ <;>
        simp [he, hd]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, cells, card_product, card_erase_of_mem ax.originL,
        card_erase_of_mem ax.originR, Nat.cast_mul]

theorem pasch_defect (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o) (hc : Cap H M)
    {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (hsize : 2*r + t*M ≤ (U.card - 1) * (W.card - 1)) :
    ((r : ℝ) * t)^2 ≤ (Fintype.card V : ℝ) *
        (incidences (joins H U W o) + 2 * paschMiss H U W o) := by
  rw [pasch_miss_eq h ax]
  rw [← joins_card h ax] at hsize
  exact hereditary_disjoint h (joins_subset h ax) hc hr ht hsize

theorem pasch_discrepancy (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (ha : 0 < A) (hb : H.card ≤ A^2) :
    let F := joins H U W o
    let e := (F.card : ℝ)^2 + incidences F - F.card - paschMiss H U W o -
      (incidences F)^2 / (Fintype.card V : ℝ)
    0 ≤ e ∧ e ≤ 2 * (A : ℝ) * F.card + 4 * (Fintype.card V : ℝ) * ∑ B ∈ H, cost B := by
  dsimp only
  rw [pasch_miss_eq h ax, ← degree_variance_identity h (joins_subset h ax)]
  exact ⟨sum_nonneg (fun _ _ => sq_nonneg _), subfamily_variance h (joins_subset h ax) ha hb⟩

end
end PBD734

/-!
### Pasch failures with one cell fixed

In any family with bounded point degrees, count the blocks disjoint from
each member separately. Their counts track the sizes of the members.
-/

namespace PBD734
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] {H F : Finset (Finset V)} {A M : ℕ}

def misses (F : Finset (Finset V)) (B : Finset V) : ℝ :=
  ∑ C ∈ F, if B ∩ C = ∅ then (1:ℝ) else 0

def residual (F : Finset (Finset V)) (c : ℝ) (B : Finset V) : ℝ :=
  (F.card : ℝ) - 1 - misses F B - (c - 1) * B.card

theorem residual_eq (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    {B : Finset V} (hb : B ∈ F) (c : ℝ) :
    residual F c B = ∑ x ∈ B, (deg F x - c) := by
  have he : ∑ x ∈ B, deg F x = ∑ C ∈ F, ((B ∩ C).card : ℝ) := by
    have hc (x : V) : deg F x = ∑ C ∈ F, if x ∈ C then (1:ℝ) else 0 :=
      (sum_boole _ _).symm
    simp_rw [hc]
    rw [sum_comm]
    refine sum_congr rfl fun C _ => ?_
    have hf' : B.filter (fun x => x ∈ C) = B ∩ C := by ext x; simp
    rw [sum_boole, hf']
  rw [sum_sub_distrib, he, sum_const, nsmul_eq_mul]
  have hi := sum_congr (s₁ := F) (s₂ := F) rfl (fun C hc =>
    block_inter h (hf hb) (hf hc))
  rw [hi, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  simp only [residual, misses, sum_ite_eq, ite_true, hb]
  ring

variable [Fintype V] {K : ℝ}

theorem exceptional_sum (h : H.IsPairwiseBalancedDesign) (ha : 0 < A) (hb : H.card ≤ A^2) :
    ∑ x ∈ exceptional H A, deg H x ≤ 2 * (A : ℝ)^2 := by
  let E := exceptional H A
  have he : E.card ≤ A := (exceptional_count h ha hb).le
  have hc : ∑ x ∈ E, (star H x).card ≤ 2*A^2 := calc
    _ ≤ ∑ x ∈ E, ((privateBlocks H E x).card + E.card) :=
      sum_le_sum fun x _ => private_count h E x
    _ = (E.biUnion (privateBlocks H E)).card + E.card^2 := by
      rw [sum_add_distrib, card_biUnion (private_disjoint H E), sum_const, smul_eq_mul, sq]
    _ ≤ H.card + A^2 := add_le_add (card_le_card (private_subset H E)) (Nat.pow_le_pow_left he 2)
    _ ≤ _ := by omega
  unfold deg
  exact_mod_cast hc

omit [Fintype V] in
theorem degree_deviation (hk : 0 ≤ K) (hmax : ∀ x, deg F x ≤ K)
    (S : Finset V) (x : V) : (deg F x - averageDeg F S)^2 ≤ K^2 := by
  have h0 : 0 ≤ deg F x := by unfold deg; positivity
  have h1 : 0 ≤ averageDeg F S :=
    div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : averageDeg F S ≤ K := by
    by_cases hn : S.Nonempty
    · have hp : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hn
      apply (div_le_iff₀ hp).mpr
      calc
        _ ≤ ∑ _x ∈ S, K := sum_le_sum fun x _ => hmax x
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    · simpa [averageDeg, not_nonempty_iff_eq_empty.mp hn] using hk
  nlinarith [mul_nonneg (show 0 ≤ K - (deg F x - averageDeg F S) by linarith [hmax x])
    (show 0 ≤ K + (deg F x - averageDeg F S) by linarith)]

theorem bounded_variance (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (ha : 0 < A) (hb : H.card ≤ A^2) (hk : 0 ≤ K) (hmax : ∀ x, deg F x ≤ K) :
    ∑ x, (deg F x - averageDeg F univ)^2 ≤
      2 * (A : ℝ) * F.card + A * K^2 := by
  let E := exceptional H A
  let c := averageDeg F Eᶜ
  have hi : ∑ x ∈ E, (deg F x - c)^2 ≤ (A : ℝ) * K^2 := calc
    _ ≤ ∑ _x ∈ E, K^2 := sum_le_sum fun x _ => degree_deviation hk hmax Eᶜ x
    _ = (E.card : ℝ) * K^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (exceptional_count h ha hb).le)
      (sq_nonneg _)
  apply (center_le F univ c).trans
  rw [← sum_add_sum_compl E, add_comm (∑ x ∈ E, (deg F x - c)^2)]
  exact add_le_add (normal_variance h hf Eᶜ (fun _ hx => ordinary_bound H A hx) c
    (center_sum F Eᶜ)) hi

theorem residual_bound (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (ha : 0 < A) (hb : H.card ≤ A^2) (hk : 0 ≤ K) (hmax : ∀ x, deg F x ≤ K) :
    ∑ B ∈ F, (residual F (averageDeg F univ) B)^2 ≤
      4 * (A : ℝ)^2 * (F.card + K^2) := by
  let E := exceptional H A
  let u := fun x => deg F x - averageDeg F univ
  have he : ∑ x ∈ E, (deg H x - 1) * (u x)^2 ≤ 2 * (A : ℝ)^2 * K^2 := calc
    _ ≤ ∑ x ∈ E, deg H x * K^2 := by
      refine sum_le_sum fun x _ => ?_
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left (degree_deviation hk hmax univ x) (Nat.cast_nonneg _)
    _ = (∑ x ∈ E, deg H x) * K^2 := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (exceptional_sum h ha hb) (sq_nonneg _)
  have hn : ∑ x ∈ Eᶜ, (deg H x - 1) * (u x)^2 ≤
      2 * (A : ℝ) * (2 * A * F.card + A * K^2) := calc
    _ ≤ ∑ x ∈ Eᶜ, 2 * (A : ℝ) * (u x)^2 := by
      refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (sub_le_self _ zero_le_one).trans (ordinary_bound H A hx)
    _ ≤ ∑ x, 2 * (A : ℝ) * (u x)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bounded_variance h hf ha hb hk hmax) (by positivity)
  calc
    _ = ∑ B ∈ F, (∑ x ∈ B, u x)^2 := by
      refine sum_congr rfl fun B hB => ?_
      rw [residual_eq h hf hB]
    _ ≤ ∑ B ∈ H, (∑ x ∈ B, u x)^2 :=
      sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => sq_nonneg _)
    _ = ∑ x, (deg H x - 1) * (u x)^2 := centered_gram h u (center_sum F univ)
    _ ≤ _ := by
      rw [← sum_add_sum_compl E]
      linarith

omit [Fintype V] in
theorem degree_on_transversals (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    {S : Finset V} (hs : ∀ B ∈ F, ∃ y ∈ S, y ∈ B)
    {x : V} (hx : x ∉ S) : (star F x).card ≤ S.card := by
  have hex : ∀ B ∈ star F x, ∃ y ∈ S, y ∈ B :=
    fun B hb => hs B (mem_filter.mp hb).1
  let _ : Inhabited V := ⟨x⟩
  choose! g hg hmem using hex
  apply card_le_card_of_injOn g hg
  intro B hb C hc e
  have hn : x ≠ g B := fun eq => hx (eq.symm ▸ hg B hb)
  obtain ⟨hb',hxb⟩ := mem_filter.mp hb
  obtain ⟨hc',hxc⟩ := mem_filter.mp hc
  exact line_unique h (hf hb') (hf hc') hn hxb (hmem B hb) hxc (e.symm ▸ hmem C hc)

variable {U W : Finset V} {o : V} {p : V × V}

omit [Fintype V] in
theorem joins_degree (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o) (x : V) :
    deg (joins H U W o) x ≤ (max (U.card - 1) (W.card - 1) : ℕ) := by
  have hf := joins_subset h ax
  unfold deg
  apply Nat.cast_le.mpr
  by_cases hx : x ∈ U.erase o
  · have hn : x ∉ W.erase o := by
      intro hxw
      obtain ⟨hne,hxu⟩ := mem_erase.mp hx
      exact ax.diff (line_unique h ax.left ax.right hne hxu ax.originL
        (mem_erase.mp hxw).2 ax.originR)
    apply le_trans _ (le_max_right _ _)
    rw [← card_erase_of_mem ax.originR]
    refine degree_on_transversals h hf ?_ hn
    intro B hB
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
    exact ⟨_,(mem_product.mp hp).2,(join_spec h ax hp).2.2.1⟩
  · apply le_trans _ (le_max_left _ _)
    rw [← card_erase_of_mem ax.originL]
    refine degree_on_transversals h hf ?_ hx
    intro B hB
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
    exact ⟨_,(mem_product.mp hp).1,(join_spec h ax hp).2.1⟩

def cellFailures (H : Finset (Finset V)) (U W : Finset V) (o : V) (p : V × V) : ℝ :=
  ∑ q ∈ cells U W o,
    if eligible p q ∧ joinBlock H p ∩ joinBlock H q = ∅ then (1:ℝ) else 0

omit [Fintype V] in
theorem cell_failures_eq (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (hp : p ∈ cells U W o) :
    cellFailures H U W o p = misses (joins H U W o) (joinBlock H p) := by
  rw [cellFailures, misses, joins, sum_image (joins_inj h ax)]
  refine sum_congr rfl fun q hq => ?_
  by_cases hd : joinBlock H p ∩ joinBlock H q = ∅
  · rw [ite_eq_left ⟨disjoint_eligible h ax hp hq hd,hd⟩, ite_eq_left hd]
  · rw [ite_eq_right (fun e => hd e.2), ite_eq_right hd]

theorem pasch_profile (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (ha : 0 < A) (hb : H.card ≤ A^2) :
    let F := joins H U W o
    let k : ℝ := (max (U.card - 1) (W.card - 1) : ℕ)
    ∑ p ∈ cells U W o,
      ((F.card : ℝ) - 1 - cellFailures H U W o p -
        (averageDeg F univ - 1) * (joinBlock H p).card)^2 ≤
      4 * (A : ℝ)^2 * (F.card + k^2) := by
  dsimp only
  apply le_trans _ (residual_bound h (joins_subset h ax) ha hb
    (Nat.cast_nonneg _) (joins_degree h ax))
  apply le_of_eq
  rw [joins, sum_image (joins_inj h ax)]
  refine sum_congr rfl fun p hp => ?_
  rw [cell_failures_eq h ax hp]
  rfl

theorem cluster_energy {G : Finset (Finset V)} (hf : F ⊆ H) (hg : G ⊆ F)
    (hc : Cap H M) {c z w : ℝ} (hc' : 1 ≤ c)
    (hw : ∀ B ∈ G, z ≤ misses F B ∧ misses F B ≤ z+w)
    {r t : ℕ} (hr : 0 < r) (hs : 2*r + t*M ≤ G.card) (ht : w ≤ (c-1) * t) :
    (r : ℝ) * ((c-1)*t-w)^2 ≤ 4 * ∑ B ∈ F, (residual F c B)^2 := by
  obtain ⟨P,Q,a,hp,hq,hpr,hqr,hl,hh⟩ := split_sizes (hg.trans hf) hc hr hs
  have hpq : ∀ B ∈ P, ∀ C ∈ Q, (c-1)*t-w ≤ residual F c C - residual F c B := by
    intro B hB C hC
    have hcB : (a : ℝ) + t ≤ B.card := by exact_mod_cast hh B hB
    have hcC : (C.card : ℝ) ≤ a := by exact_mod_cast hl C hC
    unfold residual
    linarith [(hw B (hp hB)).1, (hw C (hq hC)).2,
      mul_le_mul_of_nonneg_left (show (C.card : ℝ) + t ≤ B.card from by linarith)
        (sub_nonneg.mpr hc')]
  have ex : ∃ T ⊆ F, T.card = r ∧
      ∀ B ∈ T, ((c-1)*t-w)^2 ≤ 4*(residual F c B)^2 := by
    by_cases hq' : ∀ C ∈ Q, (c-1)*t-w ≤ 2*residual F c C
    · refine ⟨Q,hq.trans hg,hqr,fun C hC => ?_⟩
      have hh' := pow_le_pow_left₀ (sub_nonneg.mpr ht) (hq' C hC) 2
      linarith
    · push Not at hq'
      obtain ⟨C,hC,hbad⟩ := hq'
      refine ⟨P,hp.trans hg,hpr,fun B hB => ?_⟩
      have hB' : (c-1)*t-w ≤ -2*residual F c B := by linarith [hpq B hB C hC]
      linarith [pow_le_pow_left₀ (sub_nonneg.mpr ht) hB' 2]
  obtain ⟨T,htf,htr,htb⟩ := ex
  calc
    _ = ∑ _B ∈ T, ((c-1)*t-w)^2 := by rw [sum_const, nsmul_eq_mul, htr]
    _ ≤ ∑ B ∈ T, 4*(residual F c B)^2 := sum_le_sum htb
    _ ≤ ∑ B ∈ F, 4*(residual F c B)^2 :=
      sum_le_sum_of_subset_of_nonneg htf (fun _ _ _ => by positivity)
    _ = _ := by rw [mul_sum]

theorem pasch_interval (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (ha : 0 < A) (hb : H.card ≤ A^2) (hc : Cap H M)
    {z w : ℝ} {r t : ℕ} (hr : 0 < r)
    (hmean : 1 ≤ averageDeg (joins H U W o) univ)
    (hgap : w ≤ (averageDeg (joins H U W o) univ - 1) * t)
    (hs : 2*r + t*M ≤ ((cells U W o).filter
      fun p => z ≤ cellFailures H U W o p ∧ cellFailures H U W o p ≤ z+w).card) :
    (r : ℝ) * ((averageDeg (joins H U W o) univ - 1)*t-w)^2 ≤
      16 * (A : ℝ)^2 * ((joins H U W o).card +
        ((max (U.card - 1) (W.card - 1) : ℕ) : ℝ)^2) := by
  let T := (cells U W o).filter
    fun p => z ≤ cellFailures H U W o p ∧ cellFailures H U W o p ≤ z+w
  let G := T.image (joinBlock H)
  have ht : T ⊆ cells U W o := filter_subset _ _
  have hg : G ⊆ joins H U W o := image_mono (joinBlock H) ht
  have hinj : Set.InjOn (joinBlock H) T :=
    fun _ hp _ hq e => joins_inj h ax (ht hp) (ht hq) e
  have hsize : 2*r + t*M ≤ G.card := by
    rw [show G = T.image (joinBlock H) from rfl, card_image_of_injOn hinj]
    exact hs
  have hw : ∀ B ∈ G, z ≤ misses (joins H U W o) B ∧ misses (joins H U W o) B ≤ z+w := by
    intro B hB
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
    rw [← cell_failures_eq h ax (ht hp)]
    exact (mem_filter.mp hp).2
  have he := cluster_energy (joins_subset h ax) hg hc hmean hw hr hsize hgap
  have he' := residual_bound h (joins_subset h ax) ha hb (Nat.cast_nonneg _) (joins_degree h ax)
  linarith

end
end PBD734

/-!
### Comparing grids across different axes

Both centering corrections matter. The bound is summed over all ordered
axis pairs, and allows exceptional behavior at individual axes.
-/

namespace PBD734
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {H : Finset (Finset V)}

def rectangle (g : V → V → ℝ) (U W : Finset V) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ W, g x y

theorem rectangle_identity (h : H.IsPairwiseBalancedDesign) (g : V → V → ℝ)
    (hr : ∀ x, ∑ y, g x y = 0) (hc : ∀ y, ∑ x, g x y = 0) :
    ∑ W ∈ H, ∑ U ∈ H, (rectangle g U W)^2 =
      ∑ x, ∑ y, (deg H x - 1) * (deg H y - 1) * (g x y)^2 := by
  have he (W : Finset V) : ∑ x, ∑ y ∈ W, g x y = 0 := by
    rw [sum_comm]
    simp [hc]
  calc
    _ = ∑ W ∈ H, ∑ x, (deg H x - 1)*(∑ y ∈ W, g x y)^2 :=
      sum_congr rfl fun W _ => centered_gram h (fun x => ∑ y ∈ W, g x y) (he W)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, centered_gram h (g x) (hr x), mul_sum]
      exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

def rowMean (g : V → V → ℝ) (x : V) := (∑ y, g x y) / (Fintype.card V : ℝ)
def grandMean (g : V → V → ℝ) := (∑ x, rowMean g x) / (Fintype.card V : ℝ)
def centered (g : V → V → ℝ) (x y : V) : ℝ :=
  g x y - rowMean g x - rowMean (flip g) y + grandMean g

omit [DecidableEq V] in
theorem mean_flip (g : V → V → ℝ) : grandMean (flip g) = grandMean g := by
  simp only [grandMean, rowMean, flip, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

omit [DecidableEq V] in
theorem centered_row (g : V → V → ℝ) (x : V) : ∑ y, centered g x y = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  simp only [centered, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [← mean_flip g, grandMean, mul_div_cancel₀ _ hn, rowMean, mul_div_cancel₀ _ hn]
  ring

omit [DecidableEq V] in
theorem centered_col (g : V → V → ℝ) (y : V) : ∑ x, centered g x y = 0 := by
  apply Eq.trans _ (centered_row (flip g) y)
  refine sum_congr rfl fun x _ => ?_
  rw [centered, centered, mean_flip]
  rw [show flip (flip g) = g from rfl, show flip g y x = g x y from rfl]
  ring

omit [DecidableEq V] in
theorem mean_range {g : V → V → ℝ} (hg : ∀ x y, g x y ∈ Set.Icc (0:ℝ) 1) (x : V) :
    rowMean g x ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  refine ⟨div_nonneg (sum_nonneg fun y _ => (hg x y).1) hn.le, (div_le_iff₀ hn).mpr ?_⟩
  simpa using sum_le_sum (s := (univ : Finset V)) (fun y _ => (hg x y).2)

omit [DecidableEq V] in
theorem centered_sq {g : V → V → ℝ} (hg : ∀ x y, g x y ∈ Set.Icc (0:ℝ) 1)
    (x y : V) : (centered g x y)^2 ≤ 4 := by
  have h1 := mean_range hg x
  have h2 := mean_range (g := flip g) (fun u v => hg v u) y
  have h3 : grandMean g ∈ Set.Icc (0:ℝ) 1 :=
    mean_range (g := fun _z t => rowMean g t) (fun _ t => mean_range hg t) x
  have h4 := hg x y
  simp only [Set.mem_Icc] at h1 h2 h3 h4
  have hp : 0 ≤ 2 + centered g x y := by unfold centered; linarith
  have hn : 0 ≤ 2 - centered g x y := by unfold centered; linarith
  nlinarith [mul_nonneg hp hn]

theorem rectangle_bound (h : H.IsPairwiseBalancedDesign) (hn : 1 < Fintype.card V)
    {g : V → V → ℝ} (hg : ∀ x y, g x y ∈ Set.Icc (0:ℝ) 1) :
    ∑ W ∈ H, ∑ U ∈ H, (rectangle (centered g) U W)^2 ≤ 4 * (incidences H)^2 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hp (x : V) : 1 ≤ deg H x := by
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨B,hb,hx,-⟩ := line h hy.symm
    have hpos : 1 ≤ (star H x).card := card_pos.mpr ⟨B,mem_filter.mpr ⟨hb,hx⟩⟩
    unfold deg
    exact_mod_cast hpos
  rw [rectangle_identity h (centered g) (centered_row g) (centered_col g)]
  calc
    _ ≤ ∑ x, ∑ y, deg H x * deg H y * 4 := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      have hx := hp x
      have hy := hp y
      have hx0 : 0 ≤ deg H x - 1 := by linarith
      have hy0 : 0 ≤ deg H y - 1 := by linarith
      have hy1 : 0 ≤ deg H y := by linarith
      exact mul_le_mul (mul_le_mul (by linarith) (by linarith) hy0 (by linarith))
        (centered_sq hg x y) (sq_nonneg _) (by positivity)
    _ = _ := by
      simp_rw [← sum_mul, ← mul_sum, degree_sum]
      rw [← sum_mul, degree_sum]
      ring

end
end PBD734

/-!
### Collisions of failure counts

Charge each pair to a member with larger absolute residual. This controls
the total concentration even when there are many different clusters.
-/

namespace PBD734
open Finset
noncomputable section

variable {V : Type*} [DecidableEq V] {H F : Finset (Finset V)} {A M : ℕ}
  {c w : ℝ}

def closePair (F : Finset (Finset V)) (w : ℝ) (B C : Finset V) : ℝ :=
  if |misses F B - misses F C| ≤ w then 1 else 0

def charged (F : Finset (Finset V)) (w c : ℝ) (B : Finset V) :=
  F.filter fun C => |misses F B - misses F C| ≤ w ∧
    |residual F c C| ≤ |residual F c B|

def collisions (F : Finset (Finset V)) (w : ℝ) :=
  ∑ B ∈ F, ∑ C ∈ F, closePair F w B C

theorem charge_count (F : Finset (Finset V)) (w c : ℝ) :
    collisions F w ≤ 2 * ∑ B ∈ F, ((charged F w c B).card : ℝ) := by
  let f := fun B C => if C ∈ charged F w c B then (1:ℝ) else 0
  have he (B : Finset V) : ∑ C ∈ F, f B C = ((charged F w c B).card : ℝ) := by
    have hh : F.filter (fun C => C ∈ charged F w c B) = charged F w c B := by
      ext C
      simp [charged]
    rw [show (∑ C ∈ F, f B C) = _ from sum_boole _ _, hh]
  calc
    _ ≤ ∑ B ∈ F, ∑ C ∈ F, (f B C + f C B) := by
      refine sum_le_sum fun B hB => sum_le_sum fun C hC => ?_
      unfold f closePair
      by_cases hw : |misses F B - misses F C| ≤ w
      · have hw' : |misses F C - misses F B| ≤ w := by rwa [abs_sub_comm]
        rcases le_total |residual F c B| |residual F c C| with hle | hle
        · have ht : B ∈ charged F w c C := mem_filter.mpr ⟨hB,hw',hle⟩
          rw [ite_eq_left hw, ite_eq_left ht]
          split <;> norm_num
        · have ht : C ∈ charged F w c B := mem_filter.mpr ⟨hC,hw,hle⟩
          rw [ite_eq_left hw, ite_eq_left ht]
          split <;> norm_num
      · rw [ite_eq_right hw]
        split <;> split <;> norm_num
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun B C => f C B)]
      simp_rw [he]
      ring

theorem charge_span {B C : Finset V} (hC : C ∈ charged F w c B) :
    |(c-1) * ((C.card : ℝ) - B.card)| ≤ w + 2 * |residual F c B| := by
  obtain ⟨-,hw,hr⟩ := mem_filter.mp hC
  have he : (c-1) * ((C.card : ℝ) - B.card) =
      residual F c B - residual F c C + (misses F B - misses F C) := by
    unfold residual
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  linarith [abs_sub (residual F c B) (residual F c C)]

theorem charge_bound (hf : F ⊆ H) (hc : Cap H M) (hc' : 1 ≤ c) (hw : 0 ≤ w)
    (B : Finset V) :
    (c-1) * (charged F w c B).card ≤
      M * (c-1 + 2*w + 4*|residual F c B|) := by
  let S := charged F w c B
  by_cases hn : S.Nonempty
  · obtain ⟨P,hP,hlo⟩ := exists_min_image S Finset.card hn
    obtain ⟨Q,hQ,hhi⟩ := exists_max_image S Finset.card hn
    have hp := hlo Q hQ
    have hi : S ⊆ H.filter (fun C => C.card ∈ Icc P.card Q.card) := by
      intro C hC
      exact mem_filter.mpr ⟨hf (mem_filter.mp hC).1,mem_Icc.mpr ⟨hlo C hC,hhi C hC⟩⟩
    have hs : S.card ≤ (Q.card + 1 - P.card)*M := by
      simpa [Nat.card_Icc] using (card_le_card hi).trans (cap_interval hc _)
    have hcast : (S.card : ℝ) ≤ ((Q.card : ℝ) + 1 - P.card) * M := by
      have hh := Nat.cast_le (α := ℝ) |>.mpr hs
      rw [Nat.cast_mul, Nat.cast_sub (show P.card ≤ Q.card + 1 by omega),
          Nat.cast_add, Nat.cast_one] at hh
      exact hh
    have hg : (c-1)*((Q.card : ℝ) + 1 - P.card) ≤
        c-1 + 2*w + 4*|residual F c B| := by
      linarith [(abs_le.mp (charge_span hP)).1, (abs_le.mp (charge_span hQ)).2]
    apply (mul_le_mul_of_nonneg_left hcast (sub_nonneg.mpr hc')).trans
    rw [← mul_assoc, mul_comm _ (M : ℝ)]
    exact mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)
  · change (c-1) * (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero]
    have h0 := sub_nonneg.mpr hc'
    positivity

theorem collision_energy (hf : F ⊆ H) (hc : Cap H M) (hc' : 1 ≤ c) (hw : 0 ≤ w)
    {R : ℝ} (hR : ∑ B ∈ F, (residual F c B)^2 ≤ R) :
    (c-1) * collisions F w ≤
      2 * M * (F.card * (c-1 + 2*w) + 4*Real.sqrt (F.card * R)) := by
  have he : ∑ B ∈ F, |residual F c B| ≤ Real.sqrt (F.card * R) := by
    have cs := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun B => |residual F c B|)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at cs
    exact Real.le_sqrt_of_sq_le (cs.trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)))
  calc
    _ ≤ (c-1) * (2 * ∑ B ∈ F, ((charged F w c B).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (charge_count F w c) (sub_nonneg.mpr hc')
    _ = 2 * ∑ B ∈ F, (c-1) * ((charged F w c B).card : ℝ) := by
      rw [← mul_sum]
      ring
    _ ≤ 2 * ∑ B ∈ F, M * (c-1 + 2*w + 4*|residual F c B|) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun B _ => charge_bound hf hc hc' hw B)
        (by norm_num)
    _ = 2 * M * (F.card * (c-1 + 2*w) + 4 * ∑ B ∈ F, |residual F c B|) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ _ := by gcongr

variable [Fintype V] {U W : Finset V} {o : V}

theorem collision_bound (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (ha : 0 < A) (hb : H.card ≤ A^2) (hc : Cap H M)
    {K : ℝ} (hk : 0 ≤ K) (hmax : ∀ x, deg F x ≤ K)
    (hc' : 1 ≤ averageDeg F univ) (hw : 0 ≤ w) :
    let m := averageDeg F univ
    (m-1) * collisions F w ≤
      2 * M * (F.card * (m-1 + 2*w) +
        4*Real.sqrt (F.card * (4 * (A : ℝ)^2 * (F.card + K^2)))) :=
  collision_energy hf hc hc' hw (residual_bound h hf ha hb hk hmax)

theorem pasch_collisions (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (ha : 0 < A) (hb : H.card ≤ A^2) (hc : Cap H M)
    (hc' : 1 ≤ averageDeg (joins H U W o) univ) (hw : 0 ≤ w) :
    let F := joins H U W o
    let m := averageDeg F univ
    let K : ℝ := (max (U.card - 1) (W.card - 1) : ℕ)
    (m-1) * (∑ p ∈ cells U W o, ∑ q ∈ cells U W o,
        if |cellFailures H U W o p - cellFailures H U W o q| ≤ w then (1:ℝ) else 0) ≤
      2 * M * (F.card * (m-1 + 2*w) +
        4*Real.sqrt (F.card * (4 * (A : ℝ)^2 * (F.card + K^2)))) := by
  dsimp only
  apply le_trans _ (collision_bound h (joins_subset h ax) ha hb hc
    (Nat.cast_nonneg _) (joins_degree h ax) hc' hw)
  apply le_of_eq
  congr 1
  rw [collisions, joins, sum_image (joins_inj h ax)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_image (joins_inj h ax)]
  refine sum_congr rfl fun q hq => ?_
  rw [cell_failures_eq h ax hp, cell_failures_eq h ax hq]
  rfl

end
end PBD734

/-!
### The eventual real-cap consequence of the collision bound
-/

namespace PBD734
open Finset Filter
noncomputable section

variable {V : Type*} [DecidableEq V] {H F : Finset (Finset V)} {M : ℕ}

theorem small_sizes (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H) (hc : Cap H M)
    {s : ℝ} (hs : 0 ≤ s) :
    ((F.filter fun B => (B.card : ℝ) ≤ s).card : ℝ) ≤ s * M := by
  have ht : F.filter (fun B => (B.card : ℝ) ≤ s) ⊆ H.filter (fun B => B.card ∈ Icc 1 ⌊s⌋₊) := by
    intro B hb
    obtain ⟨hb', hsmall⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hf hb',mem_Icc.mpr
      ⟨le_trans (by decide : 1 ≤ 2) (h.1 B (hf hb')),Nat.le_floor hsmall⟩⟩
  have hcard := (card_le_card ht).trans (cap_interval hc _)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact le_trans (by exact_mod_cast hcard :
    ((F.filter fun B => (B.card : ℝ) ≤ s).card : ℝ) ≤ (⌊s⌋₊ : ℝ)*M)
      (mul_le_mul_of_nonneg_right (Nat.floor_le hs) (Nat.cast_nonneg _))

theorem incidence_cutoff (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H) (hc : Cap H M)
    {s : ℝ} (hs : 0 ≤ s) :
    s * (F.card - s * M) ≤ incidences F := by
  let S := F.filter fun B => (B.card : ℝ) ≤ s
  let T := F.filter fun B => ¬ (B.card : ℝ) ≤ s
  have hs' : (S.card : ℝ) ≤ s * M := small_sizes h hf hc hs
  have ht : (S.card : ℝ) + T.card = F.card := by
    exact_mod_cast (show S.card + T.card = F.card from card_filter_add_card_filter_not _)
  calc
    _ ≤ s * T.card := mul_le_mul_of_nonneg_left (by linarith) hs
    _ = ∑ _B ∈ T, s := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ B ∈ T, (B.card : ℝ) :=
      sum_le_sum fun B hb => le_of_lt (not_le.mp (mem_filter.mp hb).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

variable [Fintype V]

theorem pair_budget (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H) :
    ∑ B ∈ F, (B.card : ℝ) * (B.card - 1 : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
  have hd : (F : Set (Finset V)).PairwiseDisjoint offDiag := by
    intro B hb C hc hne
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hp hq
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
    obtain ⟨hx',hy',-⟩ := mem_offDiag.mp hq
    exact hne (line_unique h (hf hb) (hf hc) hxy hx hy hx' hy')
  calc
    _ = ∑ B ∈ F, (B.offDiag.card : ℝ) := by
      refine sum_congr rfl fun B hb => ?_
      have he : B.offDiag.card = B.card * (B.card - 1) := by simp [Nat.mul_sub]
      rw [he, Nat.cast_mul, Nat.cast_sub ((by decide : 1 ≤ 2).trans (h.1 B (hf hb))),
        Nat.cast_one]
    _ = ((F.biUnion offDiag).card : ℝ) := by rw [card_biUnion hd, Nat.cast_sum]
    _ ≤ _ := by
      have hh := card_le_univ (F.biUnion offDiag)
      rw [Fintype.card_prod, ← sq] at hh
      exact_mod_cast hh

theorem block_budget (h : H.IsPairwiseBalancedDesign) (hc : Cap H M)
    {q : ℝ} (hq : 1 ≤ q) (hn : (Fintype.card V : ℝ) = q^2) :
    (H.card : ℝ) ≤ (q+1) * M + q^2 := by
  let S := H.filter fun B => (B.card : ℝ) ≤ q+1
  let T := H.filter fun B => ¬ (B.card : ℝ) ≤ q+1
  have hlo : (S.card : ℝ) ≤ (q+1) * M := small_sizes h (Subset.refl _) hc (by linarith)
  have he : (S.card : ℝ) + T.card = H.card := by
    exact_mod_cast (show S.card + T.card = H.card from card_filter_add_card_filter_not _)
  have hhi : (T.card : ℝ) * q^2 ≤ q^2 * q^2 := calc
    _ = ∑ _B ∈ T, q^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ B ∈ T, (B.card : ℝ) * (B.card - 1 : ℝ) := by
      refine sum_le_sum fun B hb => ?_
      have hB : ¬ (B.card : ℝ) ≤ q+1 := (mem_filter.mp hb).2
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    _ ≤ (Fintype.card V : ℝ)^2 := pair_budget h (filter_subset _ _)
    _ = _ := by rw [hn, sq (q^2)]
  have hq' : 0 < q := by linarith
  have hh := le_of_mul_le_mul_right hhi (pow_pos hq' 2)
  linarith

omit [Fintype V] in
theorem scaled_grid {q δ B a b f : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (ha : δ*q ≤ a) (hb : δ*q ≤ b) (he : f = a*b) (hf : f ≤ B*q^2) :
    δ^2*q^2 ≤ f ∧ max a b ≤ (B/δ)*q := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hu : max a b * (δ*q) ≤ B*q^2 := by
    apply le_trans _ hf
    rw [he]
    rcases le_total a b with h | h
    · rw [max_eq_right h, mul_comm b]
      exact mul_le_mul_of_nonneg_right ha hb'.le
    · rw [max_eq_left h]
      exact mul_le_mul_of_nonneg_left hb ha'.le
  refine ⟨?_, le_of_mul_le_mul_right (hu.trans_eq ?_) (show 0 < δ*q by positivity)⟩
  · rw [he, ← mul_pow]
    rw [sq]
    exact mul_le_mul ha hb (by positivity) ha'.le
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_assoc, mul_right_comm (B*q) δ q,
        mul_assoc B q q, ← sq, mul_div_cancel_right₀ _ hδ.ne']

theorem grid_mean_floor (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (hc : Cap H M) {q δ C : ℝ} (hq : 0 < q) (hδ : 0 < δ) (hC : 0 < C)
    (hn : (Fintype.card V : ℝ) = q^2) (hm : (M : ℝ) ≤ C*q)
    (hsize : δ^2*q^2 ≤ F.card) :
    (δ^2/(2*C)) * (δ^2/2) * q ≤ averageDeg F univ := by
  let s := δ^2/(2*C)
  have hs : 0 < s := by unfold s; positivity
  have ht : s*q*M ≤ (δ^2/2)*q^2 := calc
    _ ≤ s*q*(C*q) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      unfold s
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
      ring
  rw [averageDeg, card_univ, degree_sum, hn]
  apply (le_div_iff₀ (by positivity : 0 < q^2)).mpr
  apply le_trans _ (incidence_cutoff h hf hc (show 0 ≤ s*q by positivity))
  calc
    _ = s*q*((δ^2/2)*q^2) := by unfold s; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem mean_ceiling {K : ℝ} (hk : 0 ≤ K) (hmax : ∀ x, deg F x ≤ K) :
    averageDeg F univ ≤ K := by
  by_cases hn : (univ : Finset V).Nonempty
  · have hp : (0 : ℝ) < (univ : Finset V).card := by exact_mod_cast card_pos.mpr hn
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ _x : V, K := sum_le_sum fun x _ => hmax x
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  · simpa [averageDeg, not_nonempty_iff_eq_empty.mp hn] using hk

def rootFactor (B K : ℝ) :=
  Real.sqrt (B * (4 * (B+1)^2 * (B+K^2)))

def pairFactor (C B K d : ℝ) :=
  (2*C * (B*(K+2)+4*rootFactor B K))/(d/2)

theorem scale_collision {q f A k m z C B K d b : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hB : 0 < B) (hK : 0 < K) (hd : 0 < d)
    (hbig : 2 ≤ d*q) (hf : 0 ≤ f) (ha : 0 ≤ A) (hk : 0 ≤ k) (_hb : 0 ≤ b)
    (hf' : f ≤ B*q^2) (ha' : A ≤ (B+1)*q) (hk' : k ≤ K*q) (hb' : b ≤ C*q)
    (hl : d*q ≤ m) (hu : m ≤ K*q)
    (he : (m-1)*z ≤ 2*b*(f*(m-1+2*q) + 4*Real.sqrt (f*(4*A^2*(f+k^2))))) :
    z ≤ pairFactor C B K d * q^3 := by
  have hr : Real.sqrt (f*(4*A^2*(f+k^2))) ≤ rootFactor B K * q^3 := by
    refine (Real.sqrt_le_iff).mpr ⟨by unfold rootFactor; positivity,?_⟩
    calc
      _ ≤ (B*q^2) * (4*((B+1)*q)^2*((B*q^2)+(K*q)^2)) := by gcongr
      _ = _ := by
        unfold rootFactor
        rw [mul_pow (Real.sqrt _) (q^3), Real.sq_sqrt (by positivity)]
        ring
  have hm : 0 < m-1 := by linarith
  have hz : 0 ≤ pairFactor C B K d * q^3 := by unfold pairFactor rootFactor; positivity
  apply le_of_mul_le_mul_left _ hm
  apply he.trans
  have he' : m - 1 + 2*q ≤ (K+2)*q := by linarith
  have hn : 0 ≤ m - 1 + 2*q := by linarith
  calc
    _ ≤ 2*(C*q)*((B*q^2)*((K+2)*q) + 4*(rootFactor B K*q^3)) := by gcongr
    _ = (d/2*q)*(pairFactor C B K d * q^3) := by
      unfold pairFactor
      rw [div_mul_eq_mul_div _ (d/2) _, ← mul_div_assoc]
      apply (eq_div_iff (by positivity)).mpr
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hz

variable {U W : Finset V} {o : V}

def gridClose (H : Finset (Finset V)) (U W : Finset V) (o : V) (q : ℝ) : ℝ :=
  ∑ p ∈ cells U W o, ∑ r ∈ cells U W o,
    if |cellFailures H U W o p - cellFailures H U W o r| ≤ q then (1:ℝ) else 0

def densityFactor (C δ : ℝ) := (δ^2/(2*C)) * (δ^2/2)

def gridFactor (C δ : ℝ) :=
  pairFactor C (2*C+1) ((2*C+1)/δ) (densityFactor C δ)

theorem grid_scale_bound (h : H.IsPairwiseBalancedDesign) (ax : Axes H U W o)
    (hc : Cap H M) {q δ C : ℝ} (hq : 1 ≤ q) (hδ : 0 < δ) (hC : 0 < C)
    (hn : (Fintype.card V : ℝ) = q^2) (hm : (M : ℝ) ≤ C*q)
    (hbig : 2 ≤ densityFactor C δ*q)
    (ha : δ*q ≤ ((U.card - 1 : ℕ) : ℝ)) (hb : δ*q ≤ ((W.card - 1 : ℕ) : ℝ)) :
    gridClose H U W o q ≤ gridFactor C δ * q^3 := by
  let B := 2*C+1
  let A := ⌈B*q⌉₊
  let F := joins H U W o
  let k := (max (U.card - 1) (W.card - 1) : ℕ)
  have hq' : 0 < q := by linarith
  have hB : 1 ≤ B := by unfold B; linarith
  have hB' : 0 < B := by linarith
  have hblocks : (H.card : ℝ) ≤ B*q^2 := by
    apply (block_budget h hc hq hn).trans
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hm
      (show 0 ≤ q+1 by positivity)) le_rfl)
    unfold B
    nlinarith [mul_nonneg (show 0 ≤ q-1 by linarith) (show 0 ≤ C*q by positivity)]
  have hAlo : B*q ≤ (A : ℝ) := Nat.le_ceil _
  have hAhi : (A : ℝ) ≤ (B+1)*q := by
    have ht : (A : ℝ) < B*q+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hA : 0 < A := by exact_mod_cast (show (0:ℝ) < A from lt_of_lt_of_le (by positivity) hAlo)
  have hh : H.card ≤ A^2 := by
    have hu : B*q^2 ≤ (B*q)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    exact_mod_cast hblocks.trans (hu.trans (pow_le_pow_left₀ (by positivity) hAlo 2))
  have hf : F ⊆ H := joins_subset h ax
  have hf' : (F.card : ℝ) ≤ B*q^2 := (Nat.cast_le.mpr (card_le_card hf)).trans hblocks
  have he : (F.card : ℝ) =
      ((U.card-1 : ℕ) : ℝ) * ((W.card-1 : ℕ) : ℝ) := by
    unfold F
    rw [joins_card h ax, Nat.cast_mul]
  obtain ⟨hl,hu⟩ := scaled_grid hq' hδ ha hb he hf'
  have hk : (k : ℝ) ≤ B/δ*q := by simpa [k, Nat.cast_max] using hu
  have hlow : densityFactor C δ*q ≤ averageDeg F univ :=
    grid_mean_floor h hf hc hq' hδ hC hn hm hl
  have hhigh : averageDeg F univ ≤ B/δ*q :=
    (mean_ceiling (Nat.cast_nonneg _) (joins_degree h ax)).trans hk
  have hc' : 1 ≤ averageDeg F univ := by linarith
  have hd : 0 < densityFactor C δ := by unfold densityFactor; positivity
  exact scale_collision hq' hC hB' (by positivity : 0 < B/δ) hd hbig
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hf' hAhi hk hm hlow hhigh (pasch_collisions h ax hA hh hc hc' hq'.le)

theorem eventual_collisions (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      H.IsPairwiseBalancedDesign → (∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) →
      ∀ U W o, Axes H U W o → δ * Real.sqrt n ≤ ((U.card - 1 : ℕ) : ℝ) →
        δ * Real.sqrt n ≤ ((W.card - 1 : ℕ) : ℝ) →
        gridClose H U W o (Real.sqrt n) ≤ D * n * Real.sqrt n := by
  have hd : 0 < densityFactor C δ := by unfold densityFactor; positivity
  refine ⟨gridFactor C δ,by unfold gridFactor pairFactor rootFactor; positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 / densityFactor C δ)^2)
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_ge_atTop N] with n hn hnN
  intro H h hm U W o ax ha hb
  let M := ⌊C * Real.sqrt n⌋₊
  have hc : Cap H M := fun t => Nat.le_floor (hm t)
  have hm' : (M : ℝ) ≤ C * Real.sqrt n := Nat.floor_le (by positivity)
  have hq : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by simpa using
    (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have ht : 2 / densityFactor C δ ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hN.le.trans (Nat.cast_le.mpr hnN))
  have hbig := (div_le_iff₀' hd).mp ht
  have hsq : (Fintype.card (Fin n) : ℝ) = (Real.sqrt n)^2 := by
    rw [Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply (grid_scale_bound h ax hc hq hδ hC hsq hm' hbig ha hb).trans_eq
  rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]

theorem many_blocks_meet (h : H.IsPairwiseBalancedDesign) (hf : F ⊆ H)
    (hbig : Fintype.card V < 2 * F.card) : ∃ U ∈ F, ∃ W ∈ F, ∃ o, Axes H U W o := by
  by_contra hn
  have hd : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro U hU W hW hne
    refine disjoint_left.mpr ?_
    intro o ho ho'
    exact hn ⟨U,hU,W,hW,o,hf hU,hf hW,hne,ho,ho'⟩
  apply hbig.not_ge
  calc
    _ = ∑ _B ∈ F, 2 := by simp [mul_comm]
    _ ≤ ∑ B ∈ F, B.card := sum_le_sum fun B hB => h.1 B (hf hB)
    _ = (F.biUnion id).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_univ _

theorem large_axes (h : H.IsPairwiseBalancedDesign)
    (hp : ∀ B ∈ H, B.card < Fintype.card V) (hn : 1 < Fintype.card V)
    (hc : Cap H M) {s : ℝ} (hs : 0 ≤ s)
    (hsm : 2 * (s * M) < (Fintype.card V : ℝ)) :
    ∃ U W o, Axes H U W o ∧ s ≤ ((U.card - 1 : ℕ) : ℝ) ∧ s ≤ ((W.card - 1 : ℕ) : ℝ) := by
  let S := H.filter fun B => ((B.card - 1 : ℕ) : ℝ) < s
  let T := H.filter fun B => ¬ ((B.card - 1 : ℕ) : ℝ) < s
  have ht : S ⊆ H.filter (fun B => B.card ∈ Icc 2 (⌊s⌋₊+1)) := by
    intro B hB
    obtain ⟨hb,hl⟩ := mem_filter.mp hB
    have := Nat.le_floor hl.le
    exact mem_filter.mpr ⟨hb,mem_Icc.mpr ⟨h.1 B hb,by omega⟩⟩
  have hcard : S.card ≤ ⌊s⌋₊ * M := by
    simpa [Nat.card_Icc] using (card_le_card ht).trans (cap_interval hc _)
  have hlo : (S.card : ℝ) ≤ s * M :=
    le_trans (by exact_mod_cast hcard : (S.card : ℝ) ≤ (⌊s⌋₊ : ℝ) * M)
      (mul_le_mul_of_nonneg_right (Nat.floor_le hs) (Nat.cast_nonneg _))
  have hs' : 2*S.card < Fintype.card V := by
    exact_mod_cast (show 2*(S.card : ℝ) < (Fintype.card V : ℝ) by linarith)
  have he : S.card + T.card = H.card := card_filter_add_card_filter_not _
  have hb := point_count_le_blocks h hp hn
  obtain ⟨U,hU,W,hW,o,ax⟩ := many_blocks_meet h (show T ⊆ H from filter_subset _ _)
    (by omega)
  exact ⟨U,W,o,ax,le_of_not_gt (mem_filter.mp hU).2,le_of_not_gt (mem_filter.mp hW).2⟩

theorem candidate_axes {n : ℕ} (hn : 1 < n) {H : Finset (Finset (Fin n))}
    (h : H.IsPairwiseBalancedDesign) (hp : ∀ B ∈ H, B.card < n) {C : ℝ} (hC : 0 < C)
    (hc : ∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) :
    ∃ U W o, Axes H U W o ∧
      1/(4*C) * Real.sqrt n ≤ ((U.card - 1 : ℕ) : ℝ) ∧
      1/(4*C) * Real.sqrt n ≤ ((W.card - 1 : ℕ) : ℝ) := by
  let M := ⌊C * Real.sqrt n⌋₊
  have hm : Cap H M := fun t => Nat.le_floor (hc t)
  have hm' : (M : ℝ) ≤ C * Real.sqrt n := Nat.floor_le (by positivity)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine large_axes h (by simpa using hp) (by simpa using hn) hm (by positivity) ?_
  rw [Fintype.card_fin]
  calc
    _ ≤ 2*(1/(4*C)*Real.sqrt n*(C*Real.sqrt n)) := by gcongr
    _ = (n:ℝ)/2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc]
      apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
      linarith [congrArg (fun x : ℝ => C*x) (Real.sq_sqrt (Nat.cast_nonneg n))]
    _ < _ := by linarith

/-- A weaker target mentioning only the unlabelled four-line statistics
and the sizes of the two axes. It has no multiplicity hypothesis. -/
def gridTarget : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ B ∈ H, B.card < n) ∧
      (∃ U W o, Axes H U W o ∧
        δ * Real.sqrt n ≤ ((U.card - 1 : ℕ) : ℝ) ∧
        δ * Real.sqrt n ≤ ((W.card - 1 : ℕ) : ℝ)) ∧
      ∀ U W o, Axes H U W o → δ * Real.sqrt n ≤ ((U.card - 1 : ℕ) : ℝ) →
        δ * Real.sqrt n ≤ ((W.card - 1 : ℕ) : ℝ) →
        gridClose H U W o (Real.sqrt n) ≤ D * n * Real.sqrt n

/-- Only the forward implication is claimed. The premise is the full
statement of Erdős 734. -/
theorem collision_reduction
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
        (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
          ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n) :
    gridTarget := by
  obtain ⟨C,hC,hall⟩ := hy
  let δ : ℝ := 1/(4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨D,hD,hbound⟩ := eventual_collisions C δ hC hδ
  refine ⟨δ,D,hδ,hD,?_⟩
  filter_upwards [hall,hbound,eventually_ge_atTop (2:ℕ)] with n he hn htwo
  obtain ⟨H,h,hp,hc⟩ := he
  exact ⟨H,h,hp,candidate_axes htwo h hp hC hc,hn H h hc⟩

end
end PBD734
