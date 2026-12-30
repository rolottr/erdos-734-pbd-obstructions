import Design734

open Finset

namespace Design734

section Moments

variable {Ω A : Type} [Fintype Ω] [DecidableEq A] (H : Finset A)
    (w : Ω → ℝ) (E : Ω → Finset A)

def weightOn (D : Finset A) (s : Ω) : ℝ := if D ⊆ E s then w s else 0

omit [Fintype Ω] in
theorem sum_insert (hE : ∀ s, E s ⊆ H) (D : Finset A) (s : Ω) :
    (∑ e ∈ H, weightOn w E (insert e D) s) =
      weightOn w E D s * (E s).card := by
  by_cases hd : D ⊆ E s
  · simp only [weightOn,insert_subset_iff,hd,and_true,ite_true]
    rw [← sum_filter]
    have h : H.filter (fun e => e ∈ E s) = E s :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr (hE s))
    rw [h,sum_const,nsmul_eq_mul,mul_comm]
  · simp [weightOn,insert_subset_iff,hd]

def StepBound (B : ℝ) (L : ℕ) : Prop :=
  ∀ D ⊆ H, D.card < L →
    (∑ s, weightOn w E D s * (E s).card) ≤ (∑ s, weightOn w E D s) * B

theorem powers_bound (hE : ∀ s, E s ⊆ H) {B : ℝ} (hB : 0 ≤ B)
    {L : ℕ} (hstep : StepBound H w E B L) (j : ℕ) (D : Finset A) (hD : D ⊆ H)
    (hj : D.card + j ≤ L) :
    (∑ s, weightOn w E D s * ((E s).card : ℝ)^j) ≤ (∑ s, weightOn w E D s) * B^j := by
  induction j generalizing D with
  | zero => simp
  | succ j ih =>
    calc
      _ = ∑ e ∈ H, ∑ s, weightOn w E (insert e D) s * ((E s).card : ℝ)^j := by
        rw [sum_comm]
        apply sum_congr rfl
        intro s _
        rw [← sum_mul,sum_insert H w E hE,pow_succ]
        ring
      _ ≤ ∑ e ∈ H, (∑ s, weightOn w E (insert e D) s) * B^j := by
        apply sum_le_sum
        intro e he
        exact ih (insert e D) (insert_subset he hD) (by have := card_insert_le e D; omega)
      _ = (∑ s, weightOn w E D s * (E s).card) * B^j := by
        rw [← sum_mul,sum_comm]
        simp_rw [sum_insert H w E hE]
      _ ≤ ((∑ s, weightOn w E D s)*B) * B^j :=
        mul_le_mul_of_nonneg_right (hstep D hD (by omega)) (pow_nonneg hB _)
      _ = _ := by ring

end Moments

section Selection

variable {V : Type} [DecidableEq V] [Fintype V] (H : Finset (Finset V))

def hits (t : ℕ) (S : Finset V) := H.filter (fun e => (e ∩ S).card = t)

theorem sample {n L : ℕ} (w : Finset V → ℝ) (hw : ∀ S, 0 ≤ w S)
    {B : ℝ} (hB : 0 < B)
    (hstep : ∀ t, t ≤ Fintype.card V → StepBound H w (hits H t) B L)
    (hmass : (Fintype.card V + (1:ℝ)) * (∑ S, w S) <
      2^L * (∑ S : Finset V, if S.card = n then w S else 0)) :
    ∃ S : Finset V, S.card = n ∧ ∀ t, ((hits H t S).card : ℝ) ≤ 2*B := by
  by_contra! hbad
  let T := range (Fintype.card V + 1)
  have he (t : ℕ) (ht : t ∈ T) :
      (∑ S, w S * ((hits H t S).card : ℝ)^L) ≤ (∑ S, w S) * B^L := by
    have := powers_bound H w (hits H t) (fun _ => filter_subset _ _) hB.le
      (hstep t (Nat.le_of_lt_succ (mem_range.mp ht))) L ∅ (empty_subset _) (by simp)
    simpa [weightOn] using this
  have hc (S : Finset V) :
      (if S.card = n then w S else 0) * (2*B)^L ≤
      ∑ t ∈ T, w S * ((hits H t S).card : ℝ)^L := by
    split
    next hn =>
      obtain ⟨t,ht⟩ := hbad S hn
      have ht' : t ∈ T := by
        have hpos : 0 < (hits H t S).card := by exact_mod_cast (show (0:ℝ) < (hits H t S).card by linarith)
        obtain ⟨e,he⟩ := card_pos.mp hpos
        exact mem_range.mpr (Nat.lt_succ_of_le ((mem_filter.mp he).2 ▸ card_le_univ (e ∩ S)))
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht.le L) (hw _)).trans
        (single_le_sum (f := fun t => w S * ((hits H t S).card : ℝ)^L)
          (fun _ _ => mul_nonneg (hw _) (by positivity)) ht')
    next => rw [zero_mul]; exact sum_nonneg (fun _ _ => mul_nonneg (hw _) (by positivity))
  have hs := sum_le_sum (s := univ) (fun S _ => hc S)
  rw [← sum_mul,sum_comm (s := univ) (t := T)] at hs
  have hu := hs.trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul,show T.card = Fintype.card V + 1 by simp [T],Nat.cast_add,
    Nat.cast_one,mul_pow] at hu
  exact (not_lt_of_ge hu) (by
    convert mul_lt_mul_of_pos_right hmass (pow_pos hB L) using 1 <;> ring)

end Selection


section Binomial

variable {V : Type} [DecidableEq V] [Fintype V] (p : ℝ)

def mass (n : ℕ) (s : Finset V) := p^s.card * (1-p)^(n-s.card)
def atom (k t : ℕ) := (k.choose t : ℝ) * (p^t * (1-p)^(k-t))

omit [Fintype V] [DecidableEq V] in
theorem mass_card (U : Finset V) (t : ℕ) :
    (∑ T ∈ U.powerset, mass p U.card T * (if T.card = t then 1 else 0)) =
    atom p U.card t := by
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  have h : U.powerset.filter (fun T => T.card = t) = U.powersetCard t := by
    ext S
    simp
  rw [h, sum_congr rfl (g := fun _ => p^t * (1-p)^(U.card-t))
    (fun s hs => by simp [mass,(mem_powersetCard.mp hs).2])]
  simp [atom]

omit [Fintype V] [DecidableEq V] in
theorem mass_all (U : Finset V) : (∑ T ∈ U.powerset, mass p U.card T) = 1 := by
  calc
    _ = ∑ t ∈ range (U.card + 1), atom p U.card t := by
      simp_rw [← mass_card p U]
      rw [sum_comm]
      apply sum_congr rfl
      intro T hT
      have ht := Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hT))
      simp [ht]
    _ = (p+(1-p))^U.card := by
      rw [add_pow]
      apply sum_congr rfl
      intro t _
      unfold atom
      ring
    _ = 1 := by simp

theorem split_mass (U : Finset V) (F : Finset V → ℝ) :
    (∑ S : Finset V, mass p (Fintype.card V) S * F S) =
      ∑ R ∈ (univ \ U).powerset, mass p (Fintype.card V - U.card) R *
        ∑ T ∈ U.powerset, mass p U.card T * F (R ∪ T) := by
  classical
  let W := (univ : Finset V) \ U
  have hc : W.card = Fintype.card V - U.card := by
    simp [W,card_sdiff_of_subset]
  have dis (z : Finset V × Finset V) (hz : z ∈ W.powerset ×ˢ U.powerset) :
      Disjoint z.1 z.2 :=
    disjoint_left.mpr fun _ hr ht =>
      (mem_sdiff.mp ((mem_powerset.mp (mem_product.mp hz).1) hr)).2
        ((mem_powerset.mp (mem_product.mp hz).2) ht)
  have dec (z : Finset V × Finset V) (hz : z ∈ W.powerset ×ˢ U.powerset) :
      ((z.1 ∪ z.2) \ U, (z.1 ∪ z.2) ∩ U) = z := by
    obtain ⟨a,b⟩ := mem_product.mp hz
    have h1 := mem_powerset.mp a
    have h2 := mem_powerset.mp b
    apply Prod.ext
    · ext v
      specialize h1 (x := v)
      specialize h2 (x := v)
      simp [W] at h1
      simp only [mem_sdiff,mem_union]
      tauto
    · ext v
      specialize h1 (x := v)
      specialize h2 (x := v)
      simp [W] at h1
      simp only [mem_inter,mem_union]
      tauto
  symm
  simp_rw [mul_sum]
  rw [← sum_product' ]
  apply sum_bij (fun z _ => z.1 ∪ z.2)
  · intro z _; exact mem_univ _
  · intro z hz z' hz' h
    exact (dec z hz).symm.trans (by rw [h]; exact dec z' hz')
  · intro S _
    refine ⟨(S \ U,S ∩ U),mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr inter_subset_right⟩,?_⟩
    · intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hv).2⟩
    · exact sdiff_union_inter _ _
  · intro z hz
    have hR := card_le_card (mem_powerset.mp (mem_product.mp hz).1)
    have hT := card_le_card (mem_powerset.mp (mem_product.mp hz).2)
    rw [hc] at hR
    have hu := card_le_univ U
    have hadd : Fintype.card V - (z.1.card + z.2.card) =
        (Fintype.card V - U.card - z.1.card) + (U.card - z.2.card) := by omega
    unfold mass
    rw [card_union_of_disjoint (dis z hz),hadd,pow_add,pow_add]
    ring

end Binomial



section Expose

variable {V : Type} [DecidableEq V] [Fintype V] {H D : Finset (Finset V)} {p : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem mass_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) (s : Finset V) :
    0 ≤ mass p k s := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

omit [Fintype V] in
theorem unseen (hpbd : H.IsPairwiseBalancedDesign) (hd : D ⊆ H)
    {e : Finset V} (he : e ∈ H) (he' : e ∉ D) :
    e.card ≤ (e \ D.biUnion id).card + D.card := by
  have hh : e ∩ D.biUnion id ⊆ D.biUnion (fun d => e ∩ d) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_inter.mp hx
    obtain ⟨d,hD,hx'⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨d,hD,mem_inter.mpr ⟨hx,hx'⟩⟩
  have hs : (e ∩ D.biUnion id).card ≤ ∑ _ ∈ D, 1 := by
    refine (card_le_card hh).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro d hD
    exact intersect_le_one hpbd he (hd hD) (fun h => he' (h.symm ▸ hD))
  simp at hs
  have := card_sdiff_add_card_inter e (D.biUnion id)
  omega

theorem expose_bounded {d : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ)
    {e : Finset V} (he : e ∈ H)
    (hlu : e.card ≤ (e \ D.biUnion id).card + d)
    {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ k j : ℕ, k ≤ e.card → e.card ≤ k + d → j ≤ d → j ≤ t →
      atom p k (t-j) ≤ a) :
    (∑ S, weightOn (mass p (Fintype.card V)) (hits H t) (insert e D) S) ≤
      (∑ S, weightOn (mass p (Fintype.card V)) (hits H t) D S) * a := by
  let U := e \ D.biUnion id
  let G (d : Finset (Finset V)) (S : Finset V) : ℝ := if d ⊆ hits H t S then 1 else 0
  have expand (d : Finset (Finset V)) :
      (∑ S, weightOn (mass p (Fintype.card V)) (hits H t) d S) =
      ∑ S, mass p (Fintype.card V) S * G d S := by
    simp [weightOn,G]
  rw [expand,expand,split_mass p U,split_mass p U, sum_mul]
  apply sum_le_sum
  intro R hR
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nn hp hp' _ _)
  have heq (T : Finset V) (ht : T ∈ U.powerset) :
      D ⊆ hits H t (R ∪ T) ↔ D ⊆ hits H t R := by
    have same (d : Finset V) (hD : d ∈ D) : d ∩ (R ∪ T) = d ∩ R := by
      ext v
      have dis (h : v ∈ T) : v ∉ d :=
        fun h' => (mem_sdiff.mp ((mem_powerset.mp ht) h)).2 (mem_biUnion.mpr ⟨d,hD,h'⟩)
      simp only [mem_inter,mem_union]
      tauto
    constructor <;> intro hx d hD <;> have hh := hx hD <;>
      simp only [hits,mem_filter,same d hD] at hh ⊢ <;> exact hh
  have hcard (T : Finset V) (ht : T ∈ U.powerset) :
      (e ∩ (R ∪ T)).card = (e ∩ R).card + T.card := by
    have ht' : T ⊆ e := (mem_powerset.mp ht).trans sdiff_subset
    have hr : Disjoint (e ∩ R) T := disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp ((mem_powerset.mp hR) (mem_inter.mp h).2)).2 ((mem_powerset.mp ht) h')
    rw [inter_union_distrib_left,inter_eq_right.mpr ht',card_union_of_disjoint hr]
  by_cases hg : D ⊆ hits H t R
  · have hG : (∑ T ∈ U.powerset, mass p U.card T * G D (R ∪ T)) = 1 := by
      refine (sum_congr rfl ?_).trans (mass_all p U)
      intro T ht
      simp [G,(heq T ht).mpr hg]
    rw [hG,one_mul]
    by_cases hj : (e ∩ R).card ≤ t
    · have hR' : e ∩ R ⊆ e \ U :=
        fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,
          (mem_sdiff.mp ((mem_powerset.mp hR) (mem_inter.mp h).2)).2⟩
      change e.card ≤ U.card + d at hlu
      have hj' : (e ∩ R).card ≤ d := by
        have hR'' := card_le_card hR'
        rw [card_sdiff_of_subset (show U ⊆ e from sdiff_subset)] at hR''
        omega
      refine le_trans ?_ (hb U.card _ (card_le_card sdiff_subset) hlu hj' hj)
      rw [← mass_card p U]
      apply le_of_eq
      apply sum_congr rfl
      intro T ht
      have hiff : insert e D ⊆ hits H t (R ∪ T) ↔ T.card = t - (e ∩ R).card := by
        rw [insert_subset_iff,heq T ht,and_iff_left hg]
        simp only [hits,mem_filter,he,true_and,hcard T ht]
        omega
      simp only [G,hiff]
    · refine le_trans (le_of_eq (sum_eq_zero ?_)) ha
      intro T ht
      have hne : (e ∩ (R ∪ T)).card ≠ t := by rw [hcard T ht]; omega
      simp [G,insert_subset_iff,hits,hne]
  · have hG (T : Finset V) (ht : T ∈ U.powerset) : ¬ D ⊆ hits H t (R ∪ T) :=
      mt (heq T ht).mp hg
    have hz (d : Finset (Finset V)) (hs : D ⊆ d) :
        (∑ T ∈ U.powerset, mass p U.card T * G d (R ∪ T)) = 0 := by
      apply sum_eq_zero
      intro T ht
      simp [G,show ¬d ⊆ hits H t (R ∪ T) from fun h => hG T ht (hs.trans h)]
    rw [hz _ (subset_insert _ _), hz D (Subset.refl _),zero_mul]

theorem expose_one (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ)
    (hpbd : H.IsPairwiseBalancedDesign) (hd : D ⊆ H)
    {e : Finset V} (he : e ∈ H) (he' : e ∉ D)
    {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ k j : ℕ, k ≤ e.card → e.card ≤ k + D.card → j ≤ D.card → j ≤ t →
      atom p k (t-j) ≤ a) :
    (∑ S, weightOn (mass p (Fintype.card V)) (hits H t) (insert e D) S) ≤
      (∑ S, weightOn (mass p (Fintype.card V)) (hits H t) D S) * a :=
  expose_bounded hp hp' t he (unseen hpbd hd he he') ha hb

end Expose


section Smoothing

variable {V : Type} [DecidableEq V] [Fintype V] {H : Finset (Finset V)} {p B : ℝ} {L : ℕ}

def Smooth (H : Finset (Finset V)) (p : ℝ) (L : ℕ) (B : ℝ) (t : ℕ) : Prop :=
  ∃ a : Finset V → ℝ, (∀ e ∈ H, 0 ≤ a e) ∧ (∑ e ∈ H, a e) + L ≤ B ∧
    ∀ e ∈ H, ∀ k j : ℕ, k ≤ e.card → e.card ≤ k + L → j ≤ L → j ≤ t →
      atom p k (t-j) ≤ a e

theorem smooth_substeps {G : Finset (Finset V)} (hg : H ⊆ G)
    (hpbd : G.IsPairwiseBalancedDesign) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ)
    (hs : Smooth H p L B t) :
    StepBound H (mass p (Fintype.card V)) (hits H t) B L := by
  obtain ⟨a,ha,hs,hb⟩ := hs
  intro D hD hd
  let w := mass (V := V) p (Fintype.card V)
  let W := fun d : Finset (Finset V) => ∑ S, weightOn w (hits H t) d S
  have hw : 0 ≤ W D := by
    apply sum_nonneg
    intro S _
    unfold weightOn
    split
    · exact mass_nn hp hp' _ _
    · exact le_rfl
  calc
    _ = ∑ e ∈ H, W (insert e D) := by
      unfold W
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      exact (sum_insert H w (hits H t) (fun _ => filter_subset _ _) D S).symm
    _ ≤ ∑ e ∈ H, W D * (a e + if e ∈ D then 1 else 0) := by
      apply sum_le_sum
      intro e he
      by_cases h : e ∈ D
      · rw [insert_eq_of_mem h,ite_eq_left h]
        exact le_mul_of_one_le_right hw (by linarith [ha e he])
      · rw [ite_eq_right h,add_zero]
        exact expose_bounded hp hp' t he (unseen hpbd (hD.trans hg) (hg he) h) (ha e he)
          (fun k j hk hk' hj => hb e he k j hk (by omega) (by omega))
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hD,
        sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_left (le_trans (add_le_add_right
        (show (D.card : ℝ) ≤ L by exact_mod_cast hd.le) _) hs) hw

theorem smooth_steps (hpbd : H.IsPairwiseBalancedDesign) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℕ)
    (hs : Smooth H p L B t) :
    StepBound H (mass p (Fintype.card V)) (hits H t) B L :=
  smooth_substeps (Subset.refl _) hpbd hp hp' t hs

theorem sample_of_smooth {n : ℕ} (hpbd : H.IsPairwiseBalancedDesign)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hB : 0 < B)
    (hs : ∀ t, t ≤ Fintype.card V → Smooth H p L B t)
    (hm : (Fintype.card V + (1:ℝ)) < 2^L * atom p (Fintype.card V) n) :
    ∃ S : Finset V, S.card = n ∧ ∀ t, ((hits H t S).card : ℝ) ≤ 2*B := by
  apply sample H _ (mass_nn hp hp' (Fintype.card V)) hB
    (fun t ht => smooth_steps hpbd hp hp' t (hs t ht))
  have hs' := mass_all p (univ : Finset V)
  have hc := mass_card p (univ : Finset V) n
  simp only [powerset_univ,card_univ,mul_ite,mul_one,mul_zero] at hs' hc
  rwa [hs',hc,mul_one]

omit [Fintype V] in
theorem on_subset' {n : ℕ} (hpbd : H.IsPairwiseBalancedDesign)
    {S : Finset V} (hsize : ∀ e ∈ H, (e ∩ S).card < n) (hc : S.card = n)
    (ht : ∀ t, ((hits H t S).card : ℝ) ≤ B) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ, (#{e ∈ G | e.card = t} : ℝ) ≤ B := by
  let i : Fin n ≃ ↥S := Fintype.equivOfCardEq (by simp [hc])
  let f : Fin n ↪ V := i.toEmbedding.trans (Function.Embedding.subtype _)
  let g (e : Finset V) := univ.filter (fun x => f x ∈ e)
  have eq (e : Finset V) : (g e).card = (e ∩ S).card := by
    rw [← card_map (f := f)]
    apply congrArg card
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(mem_filter.mp hy).2,(i y).property⟩
    · intro h
      obtain ⟨he,hS⟩ := mem_inter.mp h
      have hf : f (i.symm ⟨x,hS⟩) = x := congrArg Subtype.val (i.apply_symm_apply _)
      exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hf.symm ▸ he⟩,hf⟩
  refine ⟨_,trace_pbd hpbd f,?_,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    change (g e).card < n
    rw [eq]
    exact hsize e he
  · intro t
    have hsub : {a ∈ traceFamily H f | a.card = t} ⊆ (hits H t S).image g := by
      intro a ha
      obtain ⟨ha',hc'⟩ := mem_filter.mp ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp ha').1
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,(eq e).symm.trans hc'⟩,rfl⟩
    exact le_trans (by exact_mod_cast (card_le_card hsub).trans card_image_le) (ht t)

omit [Fintype V] in
theorem on_subset {n : ℕ} (hpbd : H.IsPairwiseBalancedDesign)
    (hsize : ∀ e ∈ H, e.card < n) {S : Finset V} (hc : S.card = n)
    (ht : ∀ t, ((hits H t S).card : ℝ) ≤ B) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ, (#{e ∈ G | e.card = t} : ℝ) ≤ B :=
  on_subset' hpbd (fun e he => lt_of_le_of_lt (card_le_card inter_subset_left) (hsize e he)) hc ht

end Smoothing


theorem thinning {V : Type} [DecidableEq V] [Fintype V] {H : Finset (Finset V)}
    {p B : ℝ} {L n : ℕ} (hpbd : H.IsPairwiseBalancedDesign) (hsize : ∀ e ∈ H, e.card < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hB : 0 < B)
    (hs : ∀ t, t ≤ Fintype.card V → Smooth H p L B t)
    (hm : (Fintype.card V + (1:ℝ)) < 2^L * atom p (Fintype.card V) n) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ, (#{e ∈ G | e.card = t} : ℝ) ≤ 2*B := by
  obtain ⟨S,hc,ht⟩ := sample_of_smooth hpbd hp hp' hB hs hm
  exact on_subset hpbd hsize hc ht


end Design734
