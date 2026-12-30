import Dense
import Grid
import Upper

open Finset

namespace Design734
namespace Dense

variable {V X : Type} [DecidableEq V] [Fintype V] [DecidableEq X] [Fintype X]
    {H : Finset (Finset V)}

theorem pencil (hp : H.IsPairwiseBalancedDesign) (x : V) :
    (∑ e ∈ H with x ∈ e, (e.card-1)) = Fintype.card V-1 := by
  let S := H.filter (fun e => x ∈ e)
  have he (e) (he : e ∈ S) : e.card-1 =
      ∑ y ∈ univ.erase x, if y ∈ e then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [← card_erase_of_mem (mem_filter.mp he).2]
    congr 1
    ext z
    simp
  have hh (y) (hy : y ∈ univ.erase x) :
      (∑ e ∈ S, if y ∈ e then 1 else 0) = 1 := by
    obtain ⟨b,⟨hb,hx,hby⟩,hu⟩ := (pbd_iff H).mp hp |>.2 _ _ (mem_erase.mp hy).1.symm
    rw [sum_eq_single_of_mem b (mem_filter.mpr ⟨hb,hx⟩),ite_eq_left hby]
    intro e he hne
    exact ite_eq_right fun hey => hne (hu e ⟨(mem_filter.mp he).1,(mem_filter.mp he).2,hey⟩)
  change (∑ e ∈ S, (e.card-1)) = _
  rw [sum_congr rfl he,sum_comm,sum_congr rfl hh]
  simp [card_erase_of_mem]

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

theorem plane_degree (x : K × K) :
    #{e ∈ Affine.plane K | x ∈ e} = Fintype.card K+1 := by
  have he := pencil (Affine.plane_pbd K) x
  have hh (e) (h : e ∈ (Affine.plane K).filter (fun e => x ∈ e)) :
      e.card-1 = Fintype.card K-1 := by rw [Affine.plane_size _ (mem_filter.mp h).1]
  rw [sum_congr rfl hh,sum_const,smul_eq_mul,Fintype.card_prod] at he
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card K-1 by omega)
  rw [he]
  have hs : Fintype.card K*Fintype.card K = (Fintype.card K+1)*(Fintype.card K-1)+1 := by
    nlinarith only [congrArg (fun z => z*(Fintype.card K+1))
      (show Fintype.card K = Fintype.card K-1+1 by omega)]
  omega

theorem plane_card (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (Affine.plane K).card ≤ (Fintype.card K+1)*(Fintype.card K+1) := by
  apply le_trans (card_union_le _ _)
  apply le_trans (Nat.add_le_add card_image_le card_image_le)
  simp only [card_univ,card_product]
  nlinarith

theorem affine_obstruction (f : X ↪ V) (g : X ↪ K × K)
    (hp : H.IsPairwiseBalancedDesign)
    (ha : traceFamily H f ⊆ traceFamily (Affine.plane K) g)
    (hn : Fintype.card K < Fintype.card X)
    {p : ℝ} (h : (Fintype.card V : ℝ) * p = Fintype.card X)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k C : ℕ} (hk : 0 < k) (hk' : Fintype.card V ≤ k^2) (hc : H.card ≤ C*Fintype.card V)
    {M w : ℕ} (hm : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M)
    (hw : 4*(((C:ℝ)+1)*Fintype.card V*k + (Fintype.card X:ℝ)*(Fintype.card K+1)) ≤
      (Fintype.card X:ℝ)*(p*w)^2) :
    Fintype.card X ≤ 2*((2*w+1)*M) := by
  have hb : traceFamily H f ⊆ (Affine.plane K).image (tr g) :=
    fun e he => (mem_filter.mp (ha he)).1
  have hproper (e) (he : e ∈ traceFamily H f) : e.card < Fintype.card X := by
    obtain ⟨b,hb',rfl⟩ := mem_image.mp (hb he)
    rw [tr_card]
    exact lt_of_le_of_lt (card_le_card inter_subset_left) ((Affine.plane_size b hb').trans_lt hn)
  have hdeg (x : X) : #{i ∈ Affine.plane K | x ∈ tr g i} = Fintype.card K+1 := by
    simpa [tr] using plane_degree (g x)
  have hpair (x y : X) (hxy : x ≠ y) :
      #{i ∈ Affine.plane K | x ∈ tr g i ∧ y ∈ tr g i} ≤ 1 := by
    simpa [tr] using codeg (Affine.plane_pbd K) _ _ (g.injective.ne hxy)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  apply obstruction f hp hproper (by omega) h hp₀ hp₁ hb (Nat.succ_pos _) hdeg hpair
    (plane_card K) hk hk' hc hm
  simpa using hw

end Dense


namespace Coordinates

open Grid

variable {F V : Type} [Field F] [DecidableEq F] [DecidableEq V]
    {H : Finset (Finset V)} {S : Finset (F × F)}

def col (a b c : F × F) :=
   (b.1-a.1)*(c.2-a.2) = (c.1-a.1)*(b.2-a.2)

theorem col_plane [Fintype F] {e : Finset (F × F)}
    (he : e ∈ Affine.plane F) {p q : F × F} (hp : p ∈ e) (hq : q ∈ e)
    (hne : p ≠ q) (z : F × F) : z ∈ e ↔ col p q z := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases z with ⟨x,y⟩
  rcases mem_union.mp he with hv|hs
  · obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    simp only [mem_column] at hp hq ⊢
    subst c
    subst w
    have hh : d-b ≠ 0 := sub_ne_zero.mpr (fun h => hne (Prod.ext rfl h.symm))
    simp [col,hh,sub_eq_zero,eq_comm]
  · obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hs
    simp only [mem_graph,mem_univ,true_and] at hp hq ⊢
    change u*a+v=b at hp
    change u*c+v=d at hq
    subst b d
    have hh : c-a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
    change u*x+v=y ↔ (c-a)*(y-(u*a+v))=(x-a)*(u*c+v-(u*a+v))
    constructor
    · intro hy
      rw [← hy]
      ring
    · intro h
      apply mul_left_cancel₀ hh
      linear_combination -h

def Represents (H : Finset (Finset V)) (S : Finset (F × F)) (f : ↥S ↪ V) :=
  ∀ e ∈ H, ∀ p q : ↥S, p ≠ q → f p ∈ e → f q ∈ e →
    ∀ z : ↥S, f z ∈ e ↔ col p.val q.val z.val

theorem affine_trace {K : Type} [Field K] [DecidableEq K] [Fintype K]
    {X : Type} [Fintype X] [DecidableEq X] (g : X ↪ K × K) (f : X ↪ V)
    (hf : ∀ e ∈ H, ∀ p q : X, p ≠ q → f p ∈ e → f q ∈ e →
      ∀ z : X, f z ∈ e ↔ col (g p) (g q) (g z)) :
    traceFamily H f ⊆ traceFamily (Affine.plane K) g := by
  intro t ht
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hc
  obtain ⟨b,⟨hb,hp',hq'⟩,_⟩ := (pbd_iff _).mp (Affine.plane_pbd K) |>.2 _ _ (g.injective.ne hne)
  refine mem_filter.mpr ⟨mem_image.mpr ⟨b,hb,?_⟩,hc⟩
  ext z
  simp only [mem_filter,mem_univ,true_and]
  exact (col_plane hb hp' hq' (g.injective.ne hne) (g z)).trans
    (hf e he p q hne (mem_filter.mp hp).2 (mem_filter.mp hq).2 z).symm

theorem homothety (L : Subfield F) (D : Finset F) (hL : (L : Set F) = ↑D)
    [Fintype L] (f : ↥S ↪ V) (hf : Represents H S f)
    (r t x : F) (hr : r ≠ 0) :
    ∃ (i : ↥(cell S D r t x) ↪ V) (g : ↥(cell S D r t x) ↪ L × L),
      traceFamily H i ⊆ traceFamily (Affine.plane L) g := by
  let W := cell S D r t x
  let j : ↥W ↪ ↥S := ⟨fun p => ⟨p.val,(mem_filter.mp p.property).1⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : ↥S => z.val) he)⟩
  let u (p : ↥W) : L := ⟨(p.val.1-t)/r,by
    rw [← SetLike.mem_coe,hL]; exact (mem_filter.mp p.property).2.1⟩
  let v (p : ↥W) : L := ⟨(p.val.2-x)/r,by
    rw [← SetLike.mem_coe,hL]; exact (mem_filter.mp p.property).2.2⟩
  let g : ↥W ↪ L × L :=
    ⟨fun p => (u p,v p),by
      intro p q he
      apply Subtype.ext
      apply Prod.ext
      · have hu : (p.val.1-t)/r = (q.val.1-t)/r :=
          congrArg Subtype.val (congrArg Prod.fst he : u p = u q)
        exact sub_left_inj.mp ((div_left_inj' hr).mp hu)
      · have hv : (p.val.2-x)/r = (q.val.2-x)/r :=
          congrArg Subtype.val (congrArg Prod.snd he : v p = v q)
        exact sub_left_inj.mp ((div_left_inj' hr).mp hv)⟩
  refine ⟨j.trans f,g,affine_trace g (j.trans f) ?_⟩
  intro e he p q hne hp hq z
  apply (hf e he (j p) (j q) (j.injective.ne hne) hp hq (j z)).trans
  change col p.val q.val z.val ↔
    (u q-u p)*(v z-v p)=(u z-u p)*(v q-v p)
  rw [← Subtype.val_inj]
  change col p.val q.val z.val ↔
    ((q.val.1-t)/r-(p.val.1-t)/r)*((z.val.2-x)/r-(p.val.2-x)/r) =
    ((z.val.1-t)/r-(p.val.1-t)/r)*((q.val.2-x)/r-(p.val.2-x)/r)
  simp only [← sub_div,sub_sub_sub_cancel_right,div_mul_div_comm,col]
  exact ((div_left_inj' (mul_ne_zero hr hr))).symm



variable [Fintype V]

theorem finite_spike {K X : Type} [Field K] [DecidableEq K] [Fintype K]
    [DecidableEq X] [Fintype X] (f : X ↪ V) (g : X ↪ K × K)
    (hp : H.IsPairwiseBalancedDesign)
    (ha : traceFamily H f ⊆ traceFamily (Affine.plane K) g)
    {l J : ℕ} (hj : J^3 < l)
    (hm : l^2 ≤ J^2*Fintype.card X) (hq : Fintype.card K ≤ J*l)
    {k C M w : ℕ} (hk : 0 < k) (hk' : Fintype.card V ≤ k^2)
    (hc : H.card ≤ C*Fintype.card V)
    (hM : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : (J:ℝ)^2*Fintype.card V*ρ ≤ (l:ℝ)^2)
    (hw : 4*(((C:ℝ)+1)*k + (J:ℝ)*l + 1) ≤ ρ*(ρ*w)^2) :
    l^2 ≤ J^2*(2*((2*w+1)*M)) := by
  have hl : 0 < l := by omega
  have hj' : 0 < J := by
    by_contra! h
    have hh : J = 0 := by omega
    rw [hh,zero_mul] at hq
    have : 0 < Fintype.card K := Fintype.card_pos
    omega
  have hmx : Fintype.card K < Fintype.card X := by
    apply Nat.lt_of_mul_lt_mul_left (a := J^2)
    calc
      _ ≤ J^2*(J*l) := Nat.mul_le_mul_left _ hq
      _ = J^3*l := by ring
      _ < l*l := Nat.mul_lt_mul_of_pos_right hj hl
      _ ≤ _ := by rw [← sq]; exact hm
  let m := Fintype.card X
  let n := Fintype.card V
  have hmn : m ≤ n := Fintype.card_le_of_injective f f.injective
  have hm₀ : 0 < m := Nat.zero_lt_of_lt hmx
  have hn : (0:ℝ) < n := by exact_mod_cast hm₀.trans_le hmn
  let p := (m:ℝ)/n
  have hpn : (n:ℝ)*p=m := mul_div_cancel₀ _ hn.ne'
  have hpm : p ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hmn)
  have hlm : (l:ℝ)^2 ≤ (J:ℝ)^2*m := by exact_mod_cast hm
  have hpm' : ρ ≤ p := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (J:ℝ)^2*n by positivity)
    rw [mul_assoc _ _ p,hpn]
    exact hr.trans hlm
  have hh : 4*(((C:ℝ)+1)*n*k + (m:ℝ)*(Fintype.card K+1)) ≤ (m:ℝ)*(p*w)^2 := by
    have hm' : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have hq' : (Fintype.card K:ℝ) ≤ (J:ℝ)*l := by exact_mod_cast hq
    calc
      _ ≤ 4*(((C:ℝ)+1)*n*k + (n:ℝ)*((J:ℝ)*l+1)) := by gcongr
      _ = n*(4*(((C:ℝ)+1)*k + (J:ℝ)*l + 1)) := by ring
      _ ≤ n*(ρ*(ρ*w)^2) := mul_le_mul_of_nonneg_left hw hn.le
      _ ≤ n*(p*(p*w)^2) := by gcongr
      _ = _ := by rw [← mul_assoc,hpn]
  exact hm.trans (Nat.mul_le_mul_left _ (Dense.affine_obstruction f g hp ha hmx hpn
    (hρ.trans_le hpm') hpm hk hk' hc hM hh))

theorem projected_obstruction {A B T : Finset F} {E : F → F → Prop} [DecidableRel E]
    {l C : ℕ} (hl : 0 < l)
    (hd : A.card * (4*l)^2 + 8*(B.card^2*l) ≤ (Walks.edges A B E)^2 / A.card)
    (ha : A.Nonempty) (ha' : A.card ≤ C*l) (hb : B.card ≤ C*l)
    (hdeg : ∀ b ∈ B, l ≤ #{a ∈ A | E a b})
    (ht : l ≤ T.card) (ht₀ : 0 ∈ T) (ht₁ : 1 ∈ T)
    (hπ : ∀ t ∈ T, (Walks.projection A B E t).card ≤ C*l)
    (hl' : 2*Pivots.budget (C^4)*C < l)
    (f : ↥(points A B E) ↪ V) (hf : Represents H (points A B E) f)
    (hp : H.IsPairwiseBalancedDesign)
    {J : ℕ} (hJ : J = cost C * C) (hj : J^3 < l)
    {k R M w : ℕ} (hk : 0 < k) (hk' : Fintype.card V ≤ k^2)
    (hc : H.card ≤ R*Fintype.card V)
    (hM : ∀ t : ℕ, #{e ∈ H | e.card = t} ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : (J:ℝ)^2*Fintype.card V*ρ ≤ (l:ℝ)^2)
    (hw : 4*(((R:ℝ)+1)*k + (J:ℝ)*l + 1) ≤ ρ*(ρ*w)^2) :
    l^2 ≤ J^2*(2*((2*w+1)*M)) := by
  obtain ⟨L,D,hL,_,_,hq,r,hr',t,_,x,_,hm⟩ :=
    dense_grid hl hd ha ha' hb hdeg ht ht₀ ht₁ hπ hl'
  let eqv : ↥L ≃ ↥D := Equiv.cast (congrArg (fun s : Set F => ↥s) hL)
  let : Fintype L := Fintype.ofEquiv D eqv.symm
  obtain ⟨i,g,hi⟩ := homothety L D hL f hf r t x hr'
  have hq' : Fintype.card L ≤ J*l := by
    rw [Fintype.card_congr eqv,Fintype.card_coe,hJ,mul_assoc]
    exact hq.trans (Nat.mul_le_mul_left _ hb)
  refine finite_spike i g hp hi hj ?_ hq' hk hk' hc hM hρ hr hw
  rw [hJ,Fintype.card_coe]
  exact hm

end Coordinates

end Design734
