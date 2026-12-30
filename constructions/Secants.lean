import Mixing
import Layers

open Finset
open scoped BigOperators

namespace Design734
namespace Mixing

variable {X G : Type} [Fintype X] [Nonempty X] [Fintype G] [AddCommGroup G]
  {D E : X → G → ℝ} {d : X → X → G}

def Secants (d : X → X → G) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → d x y = d x z → d y z = d x y

noncomputable def degree (D E : X → G → ℝ) (x : X) := 𝔼 b, (D x b + E x b)

omit [Fintype X] [Nonempty X] in
theorem degree_floor (h : Valid D E d) (x y : X) (hne : x ≠ y) : 1 ≤ degree D E x := by
  rw [← h.gram x y hne]
  apply expect_le_expect
  intro b _
  exact add_le_add (mul_le_of_le_one_right (h.1 _ _).nn (h.1 _ _).le)
    (mul_le_of_le_one_right (h.2.1 _ _).nn (h.2.1 _ _).le)

omit [Fintype X] [Nonempty X] in
theorem clique_le (h : Valid D E d) {S : Finset X} {a : G}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d x y = a) :
    (∑ x ∈ S, degree D E x) ≤ S.card + (1:ℝ) := by
  classical
  have hh (b : G) : (∑ x ∈ S, (D x b+E x (b+a))) ≤ S.card + (1:ℝ) := by
    let T := S.filter (fun x => D x b = 1 ∧ E x (b+a) = 1)
    have ht : T.card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨hy,h₃,h₄⟩ := mem_filter.mp hy
      by_contra hxy
      have hh := h.2.2.2 x y hxy b
      rw [hs x hx y hy hxy,h₁,h₂,h₃,h₄] at hh
      norm_num at hh
    calc
      _ ≤ ∑ x ∈ S, ((1:ℝ)+ if x ∈ T then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        rcases h.1 x b with h₁|h₁ <;> rcases h.2.1 x (b+a) with h₂|h₂ <;>
          simp [T,hx,h₁,h₂]
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,
          inter_eq_right.mpr (show T ⊆ S from filter_subset _ _)]
        simpa using ht
  have he (x : X) : degree D E x = 𝔼 b, (D x b + E x (b+a)) := by
    unfold degree
    rw [expect_add_distrib,expect_add_distrib,shift]
  simp_rw [he]
  rw [← expect_sum_comm]
  exact expect_le univ_nonempty (fun b _ => hh b)

theorem one_column (h : Valid D E d) (x : X) (hdeg : 1 ≤ degree D E x) :
    (excess D E)^2 ≤ 2*(delta X+(degree D E x-1)) + (degree D E x-1)*
      (degree D E x-1) + 2*(degree D E x-1) := by
  classical
  have hp (y : X) : 1 ≤ 𝔼 b, (D x b*D y b + E x b*E y b) := by
    by_cases hxy : x = y
    · subst y
      simp only [← sq,(h.1 x _).sq,(h.2.1 x _).sq]
      exact hdeg
    · exact (h.gram x y hxy).ge
  have ha := le_expect (s := univ) univ_nonempty (fun y _ => hp y)
  rw [expect_comm] at ha
  simp only [expect_add_distrib,← mul_expect] at ha
  have hb := avg_square h
  rw [expect_add_distrib] at hb
  let V (b : G) := avg D b-D x b + (avg E b-E x b)
  have he (b : G) : V b^2 ≤
      2*((avg D b)^2+(avg E b)^2+(D x b + E x b)-
        2*(D x b*avg D b + E x b*avg E b)) := by
    unfold V
    nlinarith only [sq_nonneg ((avg D b-D x b)-(avg E b-E x b)),(h.1 x b).sq,(h.2.1 x b).sq]
  have hs : (𝔼 b, V b)^2 ≤ 𝔼 b, V b^2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ V (fun _ => (1:ℝ))
  have hv := hs.trans (expect_le_expect (fun b _ => he b))
  have hv' : (𝔼 b, V b) = excess D E - (degree D E x-1) := by
    simp only [V,degree,excess,expect_add_distrib,expect_sub_distrib]
    ring
  rw [hv'] at hv
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect] at hv
  have hu : excess D E ≤ 1 := by
    have hh : (𝔼 b, (avg D b+avg E b)) ≤ 2 := by
      apply expect_le univ_nonempty
      intro b _
      linarith [(avg_bounds h.1 b).2,(avg_bounds h.2.1 b).2]
    unfold excess
    linarith
  unfold degree at *
  rw [expect_add_distrib] at hdeg
  rw [expect_add_distrib] at hv
  unfold avg at hv hb
  rw [expect_add_distrib]
  nlinarith [mul_nonneg (sub_nonneg.mpr hdeg) (sub_nonneg.mpr hu)]



variable [DecidableEq G]

theorem clique_case (h : Valid D E d) (hs : Secants d) (hn : 2 ≤ Fintype.card X)
    {r : ℕ} (hr : 1 ≤ r) (x : X) (a : G) (hx : r < #{y | d x y = a}) :
    (excess D E)^2 ≤ 2*delta X + 5/(r:ℝ) := by
  classical
  let T := univ.filter (fun y => d x y = a)
  let S := T.erase x
  have hc : r ≤ S.card := by
    have hh : r < T.card := hx
    unfold S
    rw [card_erase_eq_ite]
    split <;> omega
  have hcl : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → d y z = a := by
    intro y hy z hz hyz
    obtain ⟨hy,hy'⟩ := mem_erase.mp hy
    obtain ⟨hz,hz'⟩ := mem_erase.mp hz
    have hey := (mem_filter.mp hy').2
    have hez := (mem_filter.mp hz').2
    exact (hs x y z hy.symm hz.symm hyz (hey.trans hez.symm)).trans hey
  have hh := clique_le h hcl
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  obtain ⟨y,_,hy⟩ : ∃ y ∈ S, degree D E y ≤ 1 + 1/(r:ℝ) := by
    by_contra! hbad
    have ht := sum_lt_sum_of_nonempty (s := S) (card_pos.mp (by omega)) hbad
    rw [sum_const,nsmul_eq_mul] at ht
    have hu : (1:ℝ) ≤ S.card * (1/(r:ℝ)) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ hp,one_mul]
      exact_mod_cast hc
    linarith
  obtain ⟨z,hz⟩ : ∃ z, y ≠ z := by
    by_contra! he
    have ht : univ ⊆ ({y} : Finset X) := fun z _ => mem_singleton.mpr (he z).symm
    have := card_le_card ht
    simp only [card_univ,card_singleton] at this
    omega
  have hf := degree_floor h y z hz
  have hv : 1/(r:ℝ) ≤ 1 := (div_le_one hp).mpr hr'
  have ht := one_column h y hf
  rw [show (5:ℝ)/r = 5*(1/(r:ℝ)) by ring]
  nlinarith [mul_le_of_le_one_left (show 0 ≤ degree D E y - 1 by linarith)
    (show degree D E y - 1 ≤ 1 by linarith)]

theorem density_of_fibers {r : ℕ} {K : ℝ} (v : X → G) (hb : ∀ a, #{x | v x = a} ≤ r)
    (hk : (Fintype.card G:ℝ) ≤ K * Fintype.card X) : Dense v (r*K) := by
  classical
  intro f hf
  have hs : (∑ x, f (v x)) ≤ r * ∑ a, f a := by
    rw [← sum_fiberwise (s := univ) v (fun x => f (v x)),mul_sum]
    apply sum_le_sum
    intro a _
    rw [sum_congr rfl (g := fun _ => f a) (fun x hx => by rw [(mem_filter.mp hx).2]),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb a) (hf a)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul hs hk (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => hf _))
  linarith

theorem secant_estimate (h : Valid D E d) (hs : Secants d) (hn : 2 ≤ Fintype.card X)
    {K : ℝ} (hk : 0 ≤ K) (hK : (Fintype.card G:ℝ) ≤ K*Fintype.card X)
    {r : ℕ} (hr : 1 ≤ r) {s u : ℝ} (hs₀ : 0 ≤ s) (hs₁ : 4*delta X ≤ s^2)
    (k : ℕ) (hu : 0 ≤ u) (hu' : delta X + 2/(k+1:ℝ) ≤ u^2) :
    (excess D E)^2 ≤ max (2*delta X + 5/(r:ℝ))
      (delta X + 2*((r*K)^k*s + u + (k+1:ℝ)*delta X + r*K*s)) := by
  classical
  by_cases hh : ∀ x a, #{y | d x y = a} ≤ r
  · exact le_max_of_le_right (near_full h (by positivity) hs₀ hs₁
      (fun x => density_of_fibers _ (hh x) hK) k hu hu')
  · push Not at hh
    obtain ⟨x,a,ha⟩ := hh
    exact le_max_of_le_left (clique_case h hs hn hr x a ha)



open Filter Topology

theorem uniform_secant (K ε : ℝ) (hk : 0 ≤ K) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {X G : Type} [Fintype X] [Nonempty X] [Fintype G] [AddCommGroup G]
      [DecidableEq G] {D E : X → G → ℝ} {d : X → X → G}, Valid D E d → Secants d →
      (Fintype.card G:ℝ) ≤ K * Fintype.card X → n₀ ≤ Fintype.card X → (excess D E)^2 < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (5/ε)
  have hr' : 0 < (r:ℝ) := lt_trans (by positivity) hr
  have hr1 : 1 ≤ r := by exact_mod_cast (show 0 < r by exact_mod_cast hr')
  have hr2 : 5/(r:ℝ) < ε := (div_lt_iff₀ hr').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hε).mp hr)
  let u := ε/8
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨k,hk'⟩ := exists_nat_gt (2/u^2)
  have hk2 : 2/(k+1:ℝ) < u^2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hk'.trans (by linarith))
  let C := (r:ℝ)*K
  let s := ε/(8*(C^k+C+1))
  have hc : 0 ≤ C := mul_nonneg hr'.le hk
  have hs : 0 < s := by unfold s; positivity
  have hsc : 2*(C^k*s+u+C*s) < ε := by
    have hh : s*(8*(C^k+C+1)) = ε := div_mul_cancel₀ _ (by positivity)
    unfold u
    linarith
  let g (t : ℝ) := max (2*t + 5/(r:ℝ))
    (t + 2*(C^k*s+u+(k+1:ℝ)*t+C*s))
  have hg : g 0 < ε := by
    unfold g
    simp only [mul_zero,zero_add,add_zero]
    exact max_lt hr2 hsc
  have hlim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 4*(1/(n:ℝ)) ≤ s^2 ∧ (1/(n:ℝ))+2/(k+1:ℝ) ≤ u^2 ∧ g (1/(n:ℝ)) < ε := by
    have hcont : Continuous g := by unfold g; fun_prop
    filter_upwards [eventually_ge_atTop 2,
      hlim.eventually (gt_mem_nhds (show (0:ℝ) < s^2/4 by positivity)),
      hlim.eventually (gt_mem_nhds (sub_pos.mpr hk2)),
      (hcont.continuousAt.tendsto.comp hlim).eventually (gt_mem_nhds hg)]
      with n hn hs' hu' hg'
    exact ⟨hn,by linarith,by linarith,hg'⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 ht
  refine ⟨n₀,?_⟩
  intro X G _ _ _ _ _ D E d h hd hK hn
  obtain ⟨hn',hs',hu',hg'⟩ := h₀ _ hn
  exact (secant_estimate h hd hn' hk hK hr1 hs.le hs' k hu.le hu').trans_lt hg'



omit [DecidableEq G] in
theorem average_lower (h : Valid D E d) (hn : 2 ≤ Fintype.card X) :
    1 ≤ 𝔼 b, ((avg D b)^2+(avg E b)^2) := by
  classical
  have hh (x y : X) : 1 ≤ 𝔼 b, (D x b*D y b + E x b*E y b) := by
    by_cases hxy : x = y
    · subst y
      obtain ⟨z,hz⟩ : ∃ z, x ≠ z := by
        by_contra! he
        have ht : univ ⊆ ({x} : Finset X) := fun z _ => mem_singleton.mpr (he z).symm
        have := card_le_card ht
        simp only [card_univ,card_singleton] at this
        omega
      simp only [← sq,(h.1 x _).sq,(h.2.1 x _).sq]
      exact degree_floor h x z hz
    · exact (h.gram x y hxy).ge
  have hs := le_expect (s := univ) univ_nonempty (fun x _ =>
    le_expect (s := univ) univ_nonempty (fun y _ => hh x y))
  simp only [expect_add_distrib] at hs
  rw [expect_add_distrib]
  have he (V : X → G → ℝ) :
      (𝔼 b, (avg V b)^2) = 𝔼 x, 𝔼 y, 𝔼 b, V x b*V y b := by
    simp_rw [avg,sq,expect_mul_expect]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [he,he]
  exact hs

noncomputable def top (D : X → G → ℝ) (ε : ℝ) : Finset G :=
  univ.filter (fun b => 1-ε < avg D b)

omit [AddCommGroup G] in
theorem window_upper (h : ∀ x b, Bit (D x b)) {ε : ℝ} (he : 0 ≤ ε) :
    (𝔼 b, (avg D b)^2) ≤ (1-ε)*(𝔼 b, avg D b) +
      ε*((top D ε).card / (Fintype.card G:ℝ)) := by
  have hh (b : G) : (avg D b)^2 ≤
      (1-ε)*avg D b + ε*(if b ∈ top D ε then 1 else 0) := by
    have hu := avg_bounds h b
    split
    · nlinarith
    next ht =>
      have hn : avg D b ≤ 1-ε := le_of_not_gt (fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩))
      nlinarith
  refine (expect_le_expect (s := univ) fun b _ => hh b).trans ?_
  rw [expect_add_distrib,← mul_expect,← mul_expect]
  apply le_of_eq
  congr 2
  rw [Fintype.expect_eq_sum_div_card,← sum_filter]
  simp

theorem window_lower (h : Valid D E d) (hn : 2 ≤ Fintype.card X)
    {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hx : (excess D E)^2 < (ε/2)^2) :
    Fintype.card G < 2*((top D ε).card+(top E ε).card) := by
  by_contra! hb
  have hb' : (top D ε).card/(Fintype.card G:ℝ)+(top E ε).card/(Fintype.card G:ℝ) ≤ 1/2 := by
    rw [← add_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast hb
  have hs := average_lower h hn
  rw [expect_add_distrib] at hs
  have hh := hs.trans (add_le_add (window_upper h.1 he.le) (window_upper h.2.1 he.le))
  have hr : excess D E < ε/2 := by nlinarith
  unfold excess at hr
  rw [expect_add_distrib] at hr
  nlinarith [mul_le_mul_of_nonneg_left hb' he.le,
    mul_le_mul_of_nonneg_left hr.le (sub_nonneg.mpr he₁)]



section Twist
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable def sec (u v : X → K) (x y : X) := (v y-v x)/(u x-u y)

omit [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X] in
theorem slope_id {u : X → K} (hu : Function.Injective u) (v : X → K)
    (x y : X) (hxy : x ≠ y) (a : K) :
    sec u v x y = a ↔ v y-v x = a*(u x-u y) :=
  div_eq_iff (sub_ne_zero.mpr (hu.ne hxy))

omit [Fintype K] [DecidableEq K] [Fintype X] [Nonempty X] in
theorem secants {u : X → K} (hu : Function.Injective u) (v : X → K) :
    Secants (sec u v) := by
  intro x y z hxy hxz hyz h
  have ha := (slope_id hu v x y hxy _).mp rfl
  have hb := (slope_id hu v x z hxz _).mp h.symm
  apply (slope_id hu v y z hyz _).mpr
  linear_combination hb-ha

def ind [DecidableEq X] (A : K → Finset X) (x : X) (b : K) : ℝ := if x ∈ A b then 1 else 0

def twist (u v : X → K) (i : Bool × K) (x : X) := i.2*u x + if i.1 then v x else 0

variable [DecidableEq X]

omit [Fintype X] [Nonempty X] [DecidableEq K] in
theorem of_twist {u : X → K} (hu : Function.Injective u) (v : X → K)
    (A B : K → Finset X)
    (hd : diffCover univ (Layers.domains A B) (twist u v)) :
    Valid (ind A) (ind B) (sec u v) := by
  have hb (C : K → Finset X) (x : X) (a : K) : Bit (ind C x a) := by
    unfold ind Bit
    split <;> simp
  refine ⟨hb _,hb _,?_,?_⟩
  · intro x y
    unfold sec
    rw [← neg_sub (v y),← neg_sub (u x),neg_div_neg_eq]
  intro x y hxy b
  let c := b+sec u v x y
  let z := b*(u x-u y)
  have he : twist u v (false,b) x - twist u v (false,b) y = z := by
    simp [twist,z,mul_sub]
  have hsl := (slope_id hu v x y hxy _).mp rfl
  have he' : twist u v (true,c) x - twist u v (true,c) y = z := by
    simp only [twist,c,z,ite_true]
    linear_combination -hsl
  have hn := sub_ne_zero.mpr (hu.ne hxy)
  have hh := hd x y hxy z
  have hnot : ¬((x ∈ A b ∧ y ∈ A b) ∧ (x ∈ B c ∧ y ∈ B c)) := by
    rintro ⟨⟨hx,hy⟩,hx',hy'⟩
    have hu : (false,b) = (true,c) :=
      hh.unique ⟨mem_univ _,hx,hy,he⟩ ⟨mem_univ _,hx',hy',he'⟩
    exact Bool.false_ne_true (congrArg Prod.fst hu)
  have hu' : x ∈ A b ∧ y ∈ A b ∨ x ∈ B c ∧ y ∈ B c := by
    obtain ⟨⟨a,t⟩,⟨_,hx,hy,ht⟩,_⟩ := hh
    cases a
    · have heq : t = b := by
        apply mul_right_cancel₀ hn
        simpa [twist,mul_sub,z] using ht
      subst t
      exact Or.inl ⟨hx,hy⟩
    · have heq : t = c := by
        apply mul_right_cancel₀ hn
        simp only [twist,ite_true] at ht he'
        linear_combination ht-he'
      subst t
      exact Or.inr ⟨hx,hy⟩
  change ind A x b * ind A y b + ind B x c * ind B y c = 1
  unfold ind
  split_ifs <;> first | norm_num1; done | tauto

omit [Nonempty X] [Field K] [DecidableEq K] in
theorem top_count (A : K → Finset X) {M : ℕ}
    (hm : ∀ t, 2 ≤ t → #{b | (A b).card = t} ≤ M)
    (hn : 3 ≤ Fintype.card X) {ε : ℝ} (_he : 0 ≤ ε) (he₁ : ε ≤ 1/2) :
    (top (ind A) ε).card ≤ (⌊ε*Fintype.card X⌋₊+1)*M := by
  let m := Fintype.card X
  let w := ⌊ε*m⌋₊ + 1
  have hn' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m; omega)
  have ht (b) (hb : b ∈ top (ind A) ε) : 2 ≤ (A b).card ∧ m-(A b).card < w := by
    have hh := (mem_filter.mp hb).2
    unfold avg ind at hh
    rw [Fintype.expect_eq_sum_div_card,← sum_filter] at hh
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at hh
    rw [lt_div_iff₀ hn'] at hh
    have h₁ : (3:ℝ) ≤ m := by exact_mod_cast hn
    have h₂ : (1:ℝ) < (A b).card := by nlinarith
    have h₃ : (m:ℝ) < (A b).card+w := by
      unfold w
      push_cast
      linarith [Nat.lt_floor_add_one (ε*m)]
    have : m < (A b).card+w := by exact_mod_cast h₃
    have : 1 < (A b).card := by exact_mod_cast h₂
    exact ⟨by omega,by omega⟩
  have ha : Set.MapsTo (fun b => m-(A b).card) (↑(top (ind A) ε)) (↑(range w)) :=
    fun b hb => mem_range.mpr (ht b hb).2
  rw [card_eq_sum_card_fiberwise ha]
  trans ∑ _ ∈ range w, M
  · apply sum_le_sum
    intro t _
    by_cases h : 2 ≤ m-t
    · refine le_trans (card_le_card ?_) (hm _ h)
      intro b hb
      have hh := (mem_filter.mp hb).2
      have hu : (A b).card ≤ m := card_le_univ _
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    · have hz : {b ∈ top (ind A) ε | m-(A b).card = t} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro b hb
        obtain ⟨hb,hk⟩ := mem_filter.mp hb
        have := (ht b hb).1
        have hu : (A b).card ≤ m := card_le_univ _
        omega
      rw [hz,card_empty]; omega
  · simp [w,m]


theorem twist_obstruction (M L : ℕ) (hm : 1 ≤ M) :
    ∃ n₀ : ℕ, ∀ {X K : Type} [Fintype X] [DecidableEq X] [Field K] [Fintype K]
      [DecidableEq K] {u : X → K} (_ : Function.Injective u) (v : X → K)
      (A B : K → Finset X), n₀ ≤ Fintype.card X → Fintype.card K ≤ L * Fintype.card X →
      diffCover univ (Layers.domains A B) (twist u v) →
      (∀ t, 2 ≤ t → #{b | (A b).card = t} ≤ M) →
      (∀ t, 2 ≤ t → #{b | (B b).card = t} ≤ M) → False := by
  let ε : ℝ := 1/(8*M)
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hm₀ : 0 < (M:ℝ) := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ 1/2 := by
    unfold ε
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨k,hk⟩ := uniform_secant (L:ℝ) ((ε/2)^2) (by positivity) (by positivity)
  refine ⟨max k (8*M),?_⟩
  intro X K _ _ _ _ _ u hu v A B hn hsize hd ha hb
  have h₁ : 8*M ≤ Fintype.card X := (le_max_right _ _).trans hn
  have h₃ : 3 ≤ Fintype.card X := by omega
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hh := of_twist hu v A B hd
  have hx := hk hh (secants hu v) (by exact_mod_cast hsize) ((le_max_left _ _).trans hn)
  have hlo := window_lower hh (by omega) he (by linarith) hx
  have hhi := hlo.trans_le (Nat.mul_le_mul_left 2
    (Nat.add_le_add (top_count A ha h₃ he.le he₁) (top_count B hb h₃ he.le he₁)))
  have hq := Fintype.card_le_of_injective u hu
  have ht : (Fintype.card X:ℝ) < 2*((⌊ε*Fintype.card X⌋₊+1:ℝ)*M +
      (⌊ε*Fintype.card X⌋₊+1:ℝ)*M) := by exact_mod_cast hq.trans_lt hhi
  have hh' := mul_le_mul_of_nonneg_right
    (Nat.floor_le (show 0 ≤ ε*Fintype.card X by positivity)) hm₀.le
  have he' : ε*Fintype.card X*M = Fintype.card X/(8:ℝ) := by unfold ε; field_simp
  have h₁' : (8:ℝ)*M ≤ Fintype.card X := by exact_mod_cast h₁
  linarith

end Twist

end Mixing


end Design734
