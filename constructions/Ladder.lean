import Coarse

open Finset Filter

namespace Design734

variable {V : Type} [DecidableEq V] [Fintype V] {H G : Finset (Finset V)}
  {M L K : ℕ} {p : ℝ}

omit [Fintype V] in
theorem touched (hpbd : G.IsPairwiseBalancedDesign) (hg : H ⊆ G) (U : Finset V) :
    #{e ∈ H | 1 < (e ∩ U).card} ≤ U.card^2 := by
  let T := H.filter (fun e => 1 < (e ∩ U).card)
  have pick (e : Finset V) (he : e ∈ T) :
      ∃ z : V × V, z ∈ U ×ˢ U ∧ z.1 ≠ z.2 ∧ z.1 ∈ e ∧ z.2 ∈ e := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (mem_filter.mp he).2
    exact ⟨(x,y),mem_product.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2⟩,
      hxy,(mem_inter.mp hx).1,(mem_inter.mp hy).1⟩
  choose z hz using pick
  have hh : T.card ≤ (U ×ˢ U).card := by
    rw [← card_attach]
    apply card_le_card_of_injOn (fun e : ↥T => z _ e.property)
    · exact fun e _ => (hz _ e.property).1
    · intro e _ f _ hef
      change z _ e.property = z _ f.property at hef
      have hh := hz _ f.property
      rw [← hef] at hh
      exact Subtype.ext (((pbd_iff _).mp hpbd).2 _ _ hh.2.1 |>.unique
        ⟨hg (mem_filter.mp e.property).1,(hz _ e.property).2.2⟩
        ⟨hg (mem_filter.mp f.property).1,hh.2.2⟩)
  simpa [T,sq] using hh

omit [DecidableEq V] [Fintype V] in
theorem windows_of_count (hg : H ⊆ G)
    (hm : ∀ t : ℕ, #{e ∈ G | e.card = t} ≤ M) (l : ℕ) :
    Windows H l (l*M) := by
  intro t
  let T := H.filter (fun e => t ≤ e.card ∧ e.card < t+l)
  have h : Set.MapsTo (Finset.card : Finset V → ℕ) (↑T) (↑(Ico t (t+l))) :=
    by intro e he; exact mem_Ico.mpr (mem_filter.mp (show e ∈ T from he)).2
  calc
    T.card = ∑ i ∈ Ico t (t+l), #{e ∈ T | e.card = i} := card_eq_sum_card_fiberwise h
    _ ≤ ∑ _ ∈ Ico t (t+l), M := by
      apply sum_le_sum
      intro i _
      refine le_trans (card_le_card ?_) (hm i)
      intro e he
      exact mem_filter.mpr ⟨hg (mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
    _ = _ := by simp

omit [DecidableEq V] in
theorem small_sum (hp : 0 < p) (hp' : p ≤ 1) (hm : Windows H 1 M)
    (hmin : ∀ e ∈ H, 2 ≤ e.card) (t d : ℕ) (hd : d ≤ 1) :
    (∑ e ∈ H, atom p (e.card-d) t) ≤ M / p := by
  rw [le_div_iff₀ hp,mul_comm]
  have hw := window_sum hp.le hp' hm t (fun z => z.1.card-d) (fun k => k+d)
    (Fintype.card V+1) (by intro e _ s _; simp only; have := card_le_univ e; omega)
    (by intro e he s _; simp only; have := hmin e he; omega)
    (by intro e _ s hs j hj _; omega)
  simpa using hw

noncomputable def reserve (M : ℕ) (p : ℝ) (L K : ℕ) : ℝ := 4*M/p + L + ((L:ℝ)*K)^2

theorem small_steps (hpbd : G.IsPairwiseBalancedDesign) (hg : H ⊆ G)
    (hp : 0 < p) (hp' : p ≤ 1) (hm : Windows H 1 M)
    (hs : ∀ e ∈ H, e.card ≤ K) (t : ℕ) :
    StepBound H (mass p (Fintype.card V)) (hits H t) (reserve M p L K) L := by
  intro D hD hd
  let U := D.biUnion id
  let Z := H.filter (fun e => 1 < (e ∩ U).card)
  have hu : U.card ≤ L*K := by
    calc
      _ ≤ ∑ e ∈ D, e.card := card_biUnion_le
      _ ≤ ∑ _ ∈ D, K := sum_le_sum (fun e he => hs e (hD he))
      _ ≤ L*K := by simpa using Nat.mul_le_mul_right K hd.le
  have hz : (Z.card : ℝ) ≤ ((L:ℝ)*K)^2 := by
    exact_mod_cast (touched hpbd hg U).trans (Nat.pow_le_pow_left hu 2)
  let a := fun e : Finset V => atom p e.card t + atom p e.card (t-1) +
    atom p (e.card-1) t + atom p (e.card-1) (t-1)
  have hmin (e) (he : e ∈ H) := ((pbd_iff _).mp hpbd).1 _ (hg he)
  have hsum : (∑ e ∈ H, a e) ≤ 4*M/p := by
    dsimp [a]
    simp only [sum_add_distrib]
    have h := small_sum hp hp' hm hmin
    have h₀ := h t 0 (by decide)
    have h₁ := h (t-1) 0 (by decide)
    simp only [Nat.sub_zero] at h₀ h₁
    rw [mul_div_assoc]
    linarith [h t 1 le_rfl,h (t-1) 1 le_rfl]
  let w := mass (V := V) p (Fintype.card V)
  let W := fun d : Finset (Finset V) => ∑ S, weightOn w (hits H t) d S
  have hw : 0 ≤ W D := by
    apply sum_nonneg
    intro S _
    unfold weightOn
    split
    · exact mass_nn hp.le hp' _ _
    · exact le_rfl
  calc
    _ = ∑ e ∈ H, W (insert e D) := by
      unfold W
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      exact (sum_insert H w (hits H t) (fun _ => filter_subset _ _) D S).symm
    _ ≤ ∑ e ∈ H, W D * (a e + if 1 < (e ∩ U).card then 1 else 0) := by
      apply sum_le_sum
      intro e he
      have hu₀ := atom_nonneg hp.le hp' e.card t
      have hu₁ := atom_nonneg hp.le hp' e.card (t-1)
      have hu₂ := atom_nonneg hp.le hp' (e.card-1) t
      have hu₃ := atom_nonneg hp.le hp' (e.card-1) (t-1)
      have ha : 0 ≤ a e := by unfold a; linarith
      split
      · refine le_trans (b := W D) ?_ (le_mul_of_one_le_right hw (by linarith))
        apply sum_le_sum
        intro S _
        unfold weightOn
        split
        next h =>
          rw [ite_eq_left ((insert_subset_iff.mp h).2)]
        next =>
          split
          · exact mass_nn hp.le hp' _ _
          · exact le_rfl
      next h =>
        rw [add_zero]
        have hl : e.card ≤ (e \ D.biUnion id).card + 1 := by
          have := card_sdiff_add_card_inter e U
          change e.card ≤ (e \ U).card + 1
          omega
        apply expose_bounded hp.le hp' t he hl ha
        intro k j hk hk' hj _
        unfold a
        rcases (show k = e.card ∨ k = e.card-1 by omega) with rfl' | rfl' <;>
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
          rw [rfl'] <;> (try simp only [Nat.sub_zero]) <;> linarith
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      apply mul_le_mul_of_nonneg_left _ hw
      change (∑ e ∈ H, a e) + (Z.card:ℝ) ≤ 4*M/p + L + ((L:ℝ)*K)^2
      linarith [Nat.cast_nonneg (α := ℝ) L]

set_option maxHeartbeats 600000 in
theorem sample_two (F : Bool → Finset (Finset V)) {n : ℕ}
    (w : Finset V → ℝ) (hw : ∀ S, 0 ≤ w S) {B : ℝ} (hB : 0 < B)
    (hs : ∀ i t, StepBound (F i) w (hits (F i) t) B L)
    (hmass : 2 * (Fintype.card V + (1:ℝ)) * (∑ S, w S) <
      2^L * (∑ S : Finset V, if S.card = n then w S else 0)) :
    ∃ S : Finset V, S.card = n ∧ ∀ i t, ((hits (F i) t S).card : ℝ) ≤ 2*B := by
  by_contra! hbad
  let T := (univ : Finset Bool) ×ˢ range (Fintype.card V + 1)
  let c (z : Bool × ℕ) (S : Finset V) := ((hits (F z.1) z.2 S).card : ℝ)
  have he (z : Bool × ℕ) (_hz : z ∈ T) :
      (∑ S, w S * (c z S)^L) ≤ (∑ S, w S) * B^L := by
    have := powers_bound (F z.1) w (hits (F z.1) z.2) (fun _ => filter_subset _ _) hB.le
      (hs z.1 z.2) L ∅ (empty_subset _) (by simp)
    simpa [weightOn,c] using this
  have hc (S : Finset V) :
      (if S.card = n then w S else 0) * (2*B)^L ≤ ∑ z ∈ T, w S * (c z S)^L := by
    split
    next hn =>
      obtain ⟨i,t,ht⟩ := hbad S hn
      have ht' : (i,t) ∈ T := by
        have hpos : 0 < (hits (F i) t S).card := by
          exact_mod_cast (show (0:ℝ) < (hits (F i) t S).card by linarith)
        obtain ⟨e,he⟩ := card_pos.mp hpos
        exact mem_product.mpr ⟨mem_univ _,mem_range.mpr
          (Nat.lt_succ_of_le ((mem_filter.mp he).2 ▸ card_le_univ (e ∩ S)))⟩
      change 2*B < c (i,t) S at ht
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht.le L) (hw _)).trans
        (single_le_sum (f := fun z => w S * (c z S)^L)
          (fun _ _ => mul_nonneg (hw _) (by unfold c; positivity)) ht')
    next =>
      rw [zero_mul]
      exact sum_nonneg (fun _ _ => mul_nonneg (hw _) (by unfold c; positivity))
  have hs' := sum_le_sum (s := univ) (fun S _ => hc S)
  rw [← sum_mul,sum_comm (s := univ) (t := T)] at hs'
  have hu := hs'.trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul,show T.card = 2*(Fintype.card V+1) by simp [T],
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,mul_pow] at hu
  exact (not_lt_of_ge hu) (by
    convert mul_lt_mul_of_pos_right hmass (pow_pos hB L) using 1 <;> ring)

theorem proper_restriction (hpbd : H.IsPairwiseBalancedDesign)
    (hsize : ∀ e ∈ H, e.card < Fintype.card V) {S : Finset V}
    (ht : (hits H 1 S).card < S.card) (e : Finset V) (he : e ∈ H) :
    (e ∩ S).card < S.card := by
  by_contra! h
  have hs : S ⊆ e := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h)
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show e.card < (univ : Finset V).card by simpa using hsize e he)
  have pick (x : V) (hx : x ∈ S) : ∃ f ∈ hits H 1 S, x ∈ f := by
    obtain ⟨f,⟨hf,hx',hy'⟩,_⟩ := ((pbd_iff H).mp hpbd).2 x y (fun h => hy (h ▸ hs hx))
    refine ⟨f,mem_filter.mpr ⟨hf,?_⟩,hx'⟩
    have hu := intersect_le_one hpbd hf he (fun heq => hy (heq ▸ hy'))
    have hl := card_le_card (inter_subset_inter (Subset.refl f) hs)
    have hh := card_pos.mpr (show (f ∩ S).Nonempty from ⟨x,mem_inter.mpr ⟨hx',hx⟩⟩)
    omega
  choose f hf using pick
  apply not_le_of_gt ht
  rw [← card_attach]
  apply card_le_card_of_injOn (fun x : ↥S => f _ x.property)
  · exact fun x _ => (hf _ x.property).1
  · intro x _ z _ heq
    change f _ x.property = f _ z.property at heq
    apply Subtype.ext
    apply card_le_one.mp (Nat.le_of_eq (mem_filter.mp (hf _ x.property).1).2)
      _ (mem_inter.mpr ⟨(hf _ x.property).2,x.property⟩) _
    rw [heq]
    exact mem_inter.mpr ⟨(hf _ z.property).2,z.property⟩

theorem ladder_thinning {n : ℕ} (hpbd : H.IsPairwiseBalancedDesign)
    (hsize : ∀ e ∈ H, e.card < Fintype.card V) (hp : 0 < p) (hp' : p < 1)
    (hn : (n:ℝ) = Fintype.card V*p) (hL : 1 ≤ L) (hK : 64*(L:ℝ)^2 ≤ p*(1-p)*K)
    (hm : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M)
    (hexp : 2*(Fintype.card V + (1:ℝ))^2 < 2^L) (hlim : 4*reserve M p L K < n) :
    ∃ G : Finset (Finset (Fin n)), G.IsPairwiseBalancedDesign ∧
      (∀ e ∈ G, e.card < n) ∧ ∀ t : ℕ,
      (#{e ∈ G | e.card = t} : ℝ) ≤ 4*reserve M p L K := by
  let F : Bool → Finset (Finset V) := fun b =>
    if b then H.filter (fun e => K < e.card) else H.filter (fun e => e.card ≤ K)
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hb : 0 < reserve M p L K := by unfold reserve; positivity
  have hstep (i : Bool) (t : ℕ) :
      StepBound (F i) (mass p (Fintype.card V)) (hits (F i) t) (reserve M p L K) L := by
    have hg : F i ⊆ H := by cases i <;> exact filter_subset _ _
    cases i
    · exact small_steps hpbd hg hp hp'.le (by simpa using windows_of_count hg hm 1)
        (fun _ h => (mem_filter.mp h).2) t
    · have hbig (e : Finset V) (he : e ∈ F true) : 64*(L:ℝ)^2 ≤ p*(1-p)*e.card := by
        have hh : K < e.card := (mem_filter.mp he).2
        exact hK.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh.le)
          (mul_nonneg hp.le (sub_nonneg.mpr hp'.le)))
      apply smooth_substeps hg hpbd hp.le hp'.le
      obtain ⟨a,ha,hs,hh⟩ := coarse_smooth hp hp'.le hL hbig (windows_of_count hg hm L) t
      refine ⟨a,ha,hs.trans ?_,hh⟩
      rw [Nat.cast_mul,show 4*((L:ℝ)*M)/(p*L) = 4*M/p by field_simp]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have he : 2 * (Fintype.card V + (1:ℝ)) < 2^L * atom p (Fintype.card V) n := by
    have hc := atom_mode_mass hp hp' hn
    have ht := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2^L by positivity)
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ Fintype.card V + (1:ℝ) by positivity)
    linarith
  obtain ⟨S,hs,hc⟩ := sample_two F _ (mass_nn hp.le hp'.le (Fintype.card V)) hb hstep
    (n := n) (by
      have hs' := mass_all p (univ : Finset V)
      have hc := mass_card p (univ : Finset V) n
      simp only [powerset_univ,card_univ,mul_ite,mul_one,mul_zero] at hs' hc
      rwa [hs',hc,mul_one])
  have hcnt : ∀ t, ((hits H t S).card : ℝ) ≤ 4*reserve M p L K := by
    intro t
    have h : hits H t S ⊆ hits (F false) t S ∪ hits (F true) t S := by
      intro e he
      obtain ⟨he,ht⟩ := mem_filter.mp he
      rcases le_or_gt e.card K with hk | hk
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,hk⟩,ht⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,hk⟩,ht⟩)
    have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card h).trans (card_union_le _ _))
    rw [Nat.cast_add] at hh
    linarith [hc false t,hc true t]
  have h1 : (hits H 1 S).card < S.card := by
    rw [hs]
    exact_mod_cast (hcnt 1).trans_lt hlim
  exact on_subset' hpbd (fun e he => by rw [← hs]; exact proper_restriction hpbd hsize h1 e he) hs hcnt




theorem power_bracket (n : ℕ) (hn : 1 ≤ n) :
    ∃ L : ℕ, 1 ≤ L ∧ L^12 ≤ n ∧ n < (2*L)^12 := by
  have hex : ∃ l : ℕ, n < (l+1)^12 :=
    ⟨n,lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide) _)⟩
  let l := Nat.find hex
  have hhi : n < (l+1)^12 := Nat.find_spec hex
  have hl : 1 ≤ l := by
    by_contra! h
    rw [show l = 0 by omega] at hhi
    simp at hhi
    omega
  have hlo : l^12 ≤ n := by
    have hh := Nat.find_min hex (show l-1 < l by omega)
    rw [Nat.sub_add_cancel hl] at hh
    exact le_of_not_gt hh
  exact ⟨l,hl,hlo,hhi.trans_le (Nat.pow_le_pow_left (by omega) _)⟩

theorem ladder_window (D : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ L : ℕ, 1 ≤ L ∧ L^12 ≤ n ∧
      ∀ N : ℕ, N ≤ D*n → 2*((N:ℝ)+1)^2 < 2^L := by
  let A : ℝ := D * 2^12 + 1
  have ha : 0 < A := by unfold A; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 24 (show (1:ℝ) < 2 by norm_num)
  obtain ⟨l,hl⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / (2*A^2) by positivity)))
  filter_upwards [eventually_ge_atTop ((2*l)^12),eventually_ge_atTop 1] with n hn hn'
  obtain ⟨L,hL,hlo,hhi⟩ := power_bracket n hn'
  have hle : l ≤ L := by
    by_contra! h
    exact not_le_of_gt hhi ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h.le) _).trans hn)
  have he : (L:ℝ)^24/2^L < 1/(2*A^2) := hl L hle
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at he
  refine ⟨L,hL,hlo,?_⟩
  intro N hN
  have h1 : (1:ℝ) ≤ (L:ℝ)^12 :=
    one_le_pow₀ (by exact_mod_cast hL)
  have h2 : (N:ℝ) ≤ D*(2*(L:ℝ))^12 := by
    exact_mod_cast (hN.trans (Nat.mul_le_mul_left D hhi.le))
  have h3 : (N:ℝ)+1 ≤ A*L^12 := by
    unfold A
    rw [mul_pow] at h2
    linarith
  calc
    _ ≤ 2*(A*L^12)^2 := by gcongr
    _ = (L:ℝ)^24*(2*A^2) := by ring
    _ < _ := he


def GoodOrder (C : ℝ) (N : ℕ) : Prop :=
  ∃ H : Finset (Finset (Fin N)), H.IsPairwiseBalancedDesign ∧
    (∀ e ∈ H, e.card < N) ∧ ∀ t : ℕ, (#{e ∈ H | e.card = t} : ℝ) ≤ C*Real.sqrt N

noncomputable def ladderConstant (C : ℝ) (D : ℕ) : ℝ :=
  4 * (4*C*D^2 + 1 + (128*(D:ℝ))^2)

theorem reserve_bound {C : ℝ} {D n N : ℕ} (hC : 0 < C) (hD : 1 ≤ D)
    (hN : N ≤ D*n) (hp : 0 < p) (hpD : 1 ≤ p*D)
    (hm : (M:ℝ) ≤ C*Real.sqrt N) (hl : 1 ≤ L) (hL : L^12 ≤ n) :
    4*reserve M p L (128*D*L^2) ≤ ladderConstant C D * Real.sqrt n := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hs : Real.sqrt N ≤ D*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (show (N:ℝ) ≤ D*n by exact_mod_cast hN).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have hbig : 4*(M:ℝ)/p ≤ 4*C*D^2*Real.sqrt n := by
    rw [div_le_iff₀ hp]
    have h₁ := hm.trans (mul_le_mul_of_nonneg_left hs hC.le)
    have h₂ := mul_le_mul_of_nonneg_left hpD
      (show 0 ≤ C*D*Real.sqrt n by positivity)
    linarith
  have h6 : (L:ℝ)^6 ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast hL
  have h1 : (L:ℝ) ≤ Real.sqrt n :=
    (le_self_pow₀ (by exact_mod_cast hl) (show (6:ℕ) ≠ 0 by decide)).trans h6
  have h₂ := mul_le_mul_of_nonneg_left h6 (sq_nonneg (128*(D:ℝ)))
  unfold reserve ladderConstant
  push_cast
  linarith

theorem transfer_good {C : ℝ} {D n N : ℕ}
    (hC : 0 < C) (hD : 1 ≤ D) (hn : 1 ≤ n) (hN : N ≤ D*n) (hnN : 2*n ≤ N)
    (hL : 1 ≤ L) (hsmall : L^12 ≤ n) (hlarge : 2*((N:ℝ)+1)^2 < 2^L)
    (hlim : ladderConstant C D * Real.sqrt n < n) (hg : GoodOrder C N) :
    GoodOrder (ladderConstant C D) n := by
  obtain ⟨H,hpbd,hsize,hcnt⟩ := hg
  have hn' : 0 < n := hn
  have hN' : 0 < N := by omega
  let p := (n:ℝ)/N
  let M := ⌊C*Real.sqrt N⌋₊
  let K := 128*D*L^2
  have hp : 0 < p := by unfold p; positivity
  have hhalf : p ≤ 1/2 := by
    unfold p
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast hnN
  have hpD : 1 ≤ p*D := by
    unfold p
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast hN
  have hK : 64*(L:ℝ)^2 ≤ p*(1-p)*K := by
    have hu := mul_le_mul hpD (show 1/2 ≤ 1-p by linarith)
      (by norm_num) (by positivity)
    have hv := mul_le_mul_of_nonneg_right hu (sq_nonneg (L:ℝ))
    unfold K
    push_cast
    linarith
  have hh : 4*reserve M p L K ≤ ladderConstant C D * Real.sqrt n :=
    reserve_bound hC hD hN hp hpD (Nat.floor_le (by positivity)) hL hsmall
  obtain ⟨G,hG,hg,hcnt'⟩ := ladder_thinning hpbd (by simpa using hsize) hp
    (by linarith) (n := n) (by rw [Fintype.card_fin]; unfold p; field_simp) hL hK
    (M := M) (fun t => Nat.le_floor (hcnt t)) (by simpa using hlarge) (hh.trans_lt hlim)
  exact ⟨G,hG,hg,fun t => (hcnt' t).trans hh⟩

theorem bounded_ratio_sufficient {C : ℝ} {D : ℕ} (hC : 0 < C) (hD : 1 ≤ D)
    (h : ∀ᶠ n : ℕ in atTop, ∃ N : ℕ, n ≤ N ∧ N ≤ D*n ∧ GoodOrder C N) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ B * Real.sqrt n := by
  let B := ladderConstant C (D*2)
  have hb : 0 < B := by unfold B ladderConstant; positivity
  refine ⟨B,hb,?_⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  obtain ⟨l,hl⟩ := exists_nat_gt (B^2)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop l,eventually_ge_atTop 1,
    ladder_window (D*2)] with n hnk hnl hn hw
  obtain ⟨N,hlo,hhi,hg⟩ := hk (2*n) (by omega)
  rw [← mul_assoc] at hhi
  obtain ⟨L,hL,hsmall,hlarge⟩ := hw
  have hn' : B < Real.sqrt n := Real.lt_sqrt_of_sq_lt (hl.trans_le (Nat.cast_le.mpr hnl))
  have hlim : B * Real.sqrt n < n := by
    calc
      _ < Real.sqrt n * Real.sqrt n := mul_lt_mul_of_pos_right hn' (hb.trans hn')
      _ = _ := Real.mul_self_sqrt (by positivity)
  exact transfer_good hC (by omega) hn hhi hlo hL hsmall (hlarge N hhi) hlim hg

end Design734
