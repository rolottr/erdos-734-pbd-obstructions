import Spread

open Finset

namespace Design734
namespace Linear

variable {X I J Y : Type} [DecidableEq X] [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem slope_fisher (L : Finset X) (hL : 2 ≤ L.card)
    (R : Finset I) (D : I → Finset X)
    (h : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∃! i, i ∈ R ∧ x ∈ D i ∧ y ∈ D i)
    (hn : ∀ i ∈ R, ¬ L ⊆ D i) : L.card ≤ R.card := by
  classical
  let T (i : I) := univ.filter (fun x : ↥L => x.val ∈ D i)
  let H := (R.image T).filter (fun e => 2 ≤ e.card)
  have hpbd : H.IsPairwiseBalancedDesign := by
    refine (pbd_iff H).mpr ⟨fun _ h => (mem_filter.mp h).2,?_⟩
    intro x y hxy
    obtain ⟨i,⟨hi,hx,hy⟩,hu⟩ := h _ x.property _ y.property
      (fun heq => hxy (Subtype.ext heq))
    have hx' : x ∈ T i := mem_filter.mpr ⟨mem_univ _,hx⟩
    have hy' : y ∈ T i := mem_filter.mpr ⟨mem_univ _,hy⟩
    refine ⟨T i,⟨mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,
      one_lt_card.mpr ⟨x,hx',y,hy',hxy⟩⟩,hx',hy'⟩,?_⟩
    rintro e ⟨he,hx,hy⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    rw [hu j ⟨hj,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩]
  have hpr (e : Finset ↥L) (he : e ∈ H) : e.card < Fintype.card ↥L := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    by_contra! hle
    have hh := eq_of_subset_of_card_le (subset_univ (T i)) (by simpa using hle)
    apply hn i hi
    intro x hx
    exact (mem_filter.mp (show (⟨x,hx⟩ : ↥L) ∈ T i by rw [hh]; exact mem_univ _)).2
  have hc := fisher hpbd hpr (by simpa using hL)
  rw [Fintype.card_coe] at hc
  exact hc.trans (card_le_card (filter_subset _ _) |>.trans card_image_le)

omit [Fintype X] in
theorem slope_mass (L : Finset X) (hL : 2 ≤ L.card)
    (R : Finset I) (D : I → Finset X) (a : I → Y)
    (h : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z, ∃! i, i ∈ R ∧ x ∈ D i ∧ y ∈ D i ∧ a i = z) :
    Fintype.card Y * L.card ≤ R.card + L.card * #{i ∈ R | L ⊆ D i} := by
  classical
  have hh (z : Y) : L.card ≤ #{i ∈ R | a i = z} +
      L.card * #{i ∈ R | L ⊆ D i ∧ a i = z} := by
    by_cases hz : ∃ i ∈ R, L ⊆ D i ∧ a i = z
    · obtain ⟨i,hi,hu⟩ := hz
      have hh : 1 ≤ #{i ∈ R | L ⊆ D i ∧ a i = z} := one_le_card.mpr ⟨i,mem_filter.mpr ⟨hi,hu⟩⟩
      exact le_add_left (Nat.le_mul_of_pos_right _ hh)
    · rw [not_exists] at hz
      refine le_trans (slope_fisher L hL (R.filter (fun i => a i = z)) D ?_ ?_)
        (Nat.le_add_right _ _)
      · intro x hx y hy hxy
        simpa [ExistsUnique,and_assoc,and_left_comm,and_comm] using h x hx y hy hxy z
      · intro i hi hu
        exact hz i ⟨(mem_filter.mp hi).1,hu,(mem_filter.mp hi).2⟩
  have hs := sum_le_sum (s := univ) (fun z _ => hh z)
  have he (T : Finset I) : (∑ z, #{i ∈ T | a i = z}) = T.card := by
    exact (card_eq_sum_card_fiberwise (f := a) (t := univ) (fun _ _ => mem_univ _)).symm
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,he,← mul_sum] at hs
  rw [← he (R.filter (fun i => L ⊆ D i))]
  simpa [filter_filter] using hs

theorem full_mass (A : Finset J) (L : J → Finset X) {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ x : X, #{j ∈ A | x ∈ L j} = r)
    (hpair : ∀ x y : X, x ≠ y → #{j ∈ A | x ∈ L j ∧ y ∈ L j} ≤ 1)
    (hA : A.card ≤ r*r) (D : Finset X) :
    #{j ∈ A | L j ⊆ D} * (Fintype.card X-D.card) ≤ r^3 := by
  classical
  let C := (univ : Finset X) \ D
  let T (j : J) := univ.filter (fun x : ↥C => x.val ∈ L j)
  let n := Fintype.card ↥C
  let F := A.filter (fun j => L j ⊆ D)
  have hn : n = Fintype.card X-D.card := by simp [n,C,card_sdiff_of_subset]
  have hv := variance_indexed A T hr
    (by intro x; simpa [T] using hdeg x.val)
    (by intro x y hxy; simpa [T] using hpair x.val y.val (fun he => hxy (Subtype.ext he))) hA
  have hsub : (∑ _ ∈ F, ((n:ℝ)/r)^2) ≤ (n:ℝ)*r := by
    refine le_trans ?_ hv
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show F ⊆ A from filter_subset _ _)
      (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro j hj
    have hh : T j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact (mem_sdiff.mp x.property).2 ((mem_filter.mp hj).2 (mem_filter.mp hx).2)
    simp [hh,n]
  rw [sum_const,nsmul_eq_mul] at hsub
  rw [← hn]
  by_cases hn' : 0 < n
  · have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn'
    have h : (F.card:ℝ) * n ≤ (r:ℝ)^3 := by
      field_simp at hsub
      nlinarith
    exact_mod_cast h
  · simp [Nat.eq_zero_of_not_pos hn']




omit [DecidableEq X] in
theorem window_mass (R : Finset I) (D : I → Finset X) {M : ℕ}
    (hm : ∀ t, #{i ∈ R | (D i).card = t} ≤ M) (w : ℕ) :
    #{i ∈ R | Fintype.card X < (D i).card + w} ≤ w*M := by
  classical
  let T := R.filter (fun i => Fintype.card X < (D i).card + w)
  have ht : Set.MapsTo (fun i => Fintype.card X - (D i).card) (↑T) (↑(range w)) := by
    intro i hi
    have hh := (mem_filter.mp (show i ∈ T from hi)).2
    apply mem_range.mpr
    change Fintype.card X-(D i).card < w
    have := card_le_univ (D i)
    omega
  rw [card_eq_sum_card_fiberwise ht]
  apply le_trans (b := ∑ _ ∈ range w, M)
  · apply sum_le_sum
    intro t _
    refine le_trans (card_le_card ?_) (hm (Fintype.card X-t))
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have := card_le_univ (D i)
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,by omega⟩
  · simp

theorem upper_flags (A : Finset J) (L : J → Finset X) {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ x : X, #{j ∈ A | x ∈ L j} = r)
    (hpair : ∀ x y : X, x ≠ y → #{j ∈ A | x ∈ L j ∧ y ∈ L j} ≤ 1)
    (hA : A.card ≤ r*r) (R : Finset I) (D : I → Finset X) {M : ℕ}
    (hm : ∀ t, #{i ∈ R | (D i).card = t} ≤ M) (w : ℕ) :
    w*(∑ j ∈ A, #{i ∈ R | L j ⊆ D i}) ≤ R.card*r^3 + w*A.card*(w*M) := by
  classical
  have hh (i : I) : w*#{j ∈ A | L j ⊆ D i} ≤
      r^3 + if Fintype.card X < (D i).card + w then w*A.card else 0 := by
    split
    · exact le_add_left (Nat.mul_le_mul_left _ (card_filter_le _ _))
    next h =>
      rw [add_zero,mul_comm]
      exact le_trans (Nat.mul_le_mul_left _ (by omega : w ≤ Fintype.card X-(D i).card))
        (full_mass A L hr hdeg hpair hA (D i))
  have hs := sum_le_sum (s := R) (fun i _ => hh i)
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    mul_comm _ (w*A.card)] at hs
  have he : (∑ j ∈ A, #{i ∈ R | L j ⊆ D i}) = ∑ i ∈ R, #{j ∈ A | L j ⊆ D i} := by
    simp_rw [card_filter]
    rw [sum_comm]
  rw [he]
  exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (window_mass R D hm w)) _)

variable [AddCommGroup Y]

theorem obstruction (A : Finset J) (L : J → Finset X) {r l : ℕ}
    (hr : 0 < r) (hl : 2 ≤ l) (hL : ∀ j ∈ A, (L j).card = l)
    (hdeg : ∀ x : X, #{j ∈ A | x ∈ L j} = r)
    (hpair : ∀ x y : X, x ≠ y → #{j ∈ A | x ∈ L j ∧ y ∈ L j} ≤ 1)
    (hA : A.card ≤ r*r) (R : Finset I) (D : I → Finset X) (h : I → X → Y)
    (hd : diffCover R D h) (a : J → I → Y)
    (ha : ∀ j ∈ A, ∀ x ∈ L j, ∀ y ∈ L j, x ≠ y → ∀ z, ∃ d,
      ∀ i ∈ R, (h i x - h i y = d ↔ a j i = z))
    {M : ℕ} (hm : ∀ t, #{i ∈ R | (D i).card = t} ≤ M) (w : ℕ) :
    w*A.card*Fintype.card Y*l ≤ w*A.card*R.card + l*(R.card*r^3 + w*A.card*(w*M)) := by
  classical
  have hj (j : J) (hj : j ∈ A) :
      Fintype.card Y * l ≤ R.card + l * #{i ∈ R | L j ⊆ D i} := by
    rw [← hL j hj]
    apply slope_mass _ (by rw [hL j hj]; exact hl) R D (a j)
    intro x hx y hy hxy z
    obtain ⟨d,hz⟩ := ha j hj x hx y hy hxy z
    obtain ⟨i,⟨hi,hx',hy',hd'⟩,hu⟩ := hd x y hxy d
    refine ⟨i,⟨hi,hx',hy',(hz i hi).mp hd'⟩,?_⟩
    rintro k ⟨hk,hxk,hyk,hz'⟩
    exact hu k ⟨hk,hxk,hyk,(hz k hk).mpr hz'⟩
  have hs := sum_le_sum hj
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,← mul_sum] at hs
  have hu := upper_flags A L hr hdeg hpair hA R D hm w
  nlinarith only [Nat.mul_le_mul_left w hs,Nat.mul_le_mul_left l hu]



section Plane

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def pos (j : Option K × K) (t : K) : K × K :=
  match j.1 with
  | none => (j.2,t)
  | some a => (t,a*t+j.2)

def line (j : Option K × K) := univ.image (pos j)

omit [Fintype K] [DecidableEq K] in
theorem pos_injective (j : Option K × K) : Function.Injective (pos j) := by
  rcases j with ⟨_|a,b⟩ <;> simp [Function.Injective,pos]

theorem line_card (j : Option K × K) : (line j).card = Fintype.card K := by
  rw [line,card_image_of_injective _ (pos_injective j),card_univ]

def through (x : K × K) (s : Option K) : K :=
  match s with
  | none => x.1
  | some a => x.2-a*x.1

theorem mem_line (x : K × K) (s : Option K) (b : K) :
    x ∈ line (s,b) ↔ b = through x s := by
  cases s
  · simp [line,pos,through,Prod.ext_iff]
  · simp [line,pos,through,Prod.ext_iff,eq_sub_iff_add_eq,add_comm]

theorem line_degree (x : K × K) :
    #{j : Option K × K | x ∈ line j} = Fintype.card K+1 := by
  let f (s : Option K) := (s,through x s)
  have he : {j ∈ (univ : Finset (Option K × K)) | x ∈ line j} = univ.image f := by
    ext ⟨s,b⟩
    simp [mem_line,f,eq_comm]
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem line_codegree (x y : K × K) (hxy : x ≠ y) :
    #{j : Option K × K | x ∈ line j ∧ y ∈ line j} ≤ 1 := by
  rw [card_le_one]
  rintro ⟨a,b⟩ hj ⟨c,d⟩ hk
  simp only [mem_filter,mem_univ,true_and,mem_line] at hj hk
  have ha := hj.1.symm.trans hj.2
  have hc := hk.1.symm.trans hk.2
  have he : a = c := by
    cases a <;> cases c
    · rfl
    · simp [through] at ha hc
      exact False.elim (hxy (Prod.ext ha (by rw [ha] at hc; exact sub_left_inj.mp hc)))
    · simp [through] at ha hc
      exact False.elim (hxy (Prod.ext hc (by rw [hc] at ha; exact sub_left_inj.mp ha)))
    · simp only [through] at ha hc
      have hn : x.1-y.1 ≠ 0 := by
        intro h
        have h' := sub_eq_zero.mp h
        rw [h'] at ha
        exact hxy (Prod.ext h' (sub_left_inj.mp ha))
      congr 1
      apply mul_right_cancel₀ hn
      linear_combination hc-ha
  exact Prod.ext he (by rw [hj.1,hk.1,he])

def dir (s : Option K) : K × K :=
  match s with
  | none => (0,1)
  | some a => (1,a)

omit [Fintype K] [DecidableEq K] in
theorem pos_sub (j : Option K × K) (t u : K) :
    pos j t - pos j u = (t-u) • dir j.1 := by
  unfold pos dir
  cases j.1 <;> ext <;> simp
  ring



theorem algebra {t q N M R : ℕ} (ht : 1 ≤ t) (htq : t*t ≤ q) (hR : R ≤ M*(q*q+1))
    (h : t*q*((q+1)*q)*N*q ≤ t*q*((q+1)*q)*R +
      q*(R*(q+1)^3+t*q*((q+1)*q)*(t*q*M))) :
    t*N ≤ 11*M*(q*q) := by
  have hq : 1 ≤ q := by nlinarith
  have ht' : t ≤ q := by nlinarith
  have hR' : R ≤ 2*M*q^2 := by nlinarith [Nat.mul_le_mul_left M (show 1 ≤ q*q by nlinarith)]
  have he : (q+1)^2 ≤ 4*q^2 := by nlinarith
  have h' : t*q^2*N ≤ t*q*R + R*(q+1)^2 + t^2*q^3*M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q*(q+1) by positivity)
    nlinarith only [h]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right q ht') hR'
  have h2 := Nat.mul_le_mul hR' he
  have h3 := Nat.mul_le_mul_right (q^3*M) htq
  nlinarith only [h',h1,h2,h3]

theorem plane_obstruction [Module K Y] (R : Finset I) (D : I → Finset (K × K))
    (h : I → (K × K) →ₗ[K] Y) (c : I → Y)
    (hd : diffCover R D (fun i x => h i x + c i))
    {M : ℕ} (hm : ∀ t, #{i ∈ R | (D i).card = t} ≤ M)
    {t : ℕ} (ht : 1 ≤ t) (htq : t*t ≤ Fintype.card K) :
    t*Fintype.card Y ≤ 11*M*(Fintype.card K*Fintype.card K) := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hr : R.card ≤ M*(q*q+1) := by
    have hu := window_mass R D hm (Fintype.card (K × K) + 1)
    have hh : {i ∈ R | Fintype.card (K × K) < (D i).card + (Fintype.card (K × K)+1)} = R := by
      exact filter_true_of_mem (by intro i _; omega)
    rw [hh,Fintype.card_prod,mul_comm _ M] at hu
    exact hu
  apply algebra ht htq hr
  let a (j : Option K × K) (i : I) := h i (dir j.1)
  have hn : (univ : Finset (Option K × K)).card = (q+1)*q := by simp [q]
  have ha (j : Option K × K) (_ : j ∈ (univ : Finset _)) (x) (hx : x ∈ line j)
      (y) (hy : y ∈ line j) (hxy : x ≠ y) (z : Y) :
      ∃ d, ∀ i ∈ R, (h i x+c i-(h i y+c i) = d ↔ a j i = z) := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    refine ⟨(u-v) • z,?_⟩
    intro i _
    rw [add_sub_add_right_eq_sub,← map_sub,pos_sub,map_smul]
    have hn' : u-v ≠ 0 := sub_ne_zero.mpr (fun he => hxy (congrArg (pos j) he))
    exact (smul_right_injective Y hn').eq_iff
  have hh := obstruction (univ : Finset (Option K × K)) line (r := q+1)
    (by omega) hq (fun j _ => line_card j) line_degree line_codegree
    (by rw [hn]; gcongr; omega) R D _ hd a ha hm (t*q)
  rw [hn] at hh
  exact hh

end Plane
end Linear


end Design734
