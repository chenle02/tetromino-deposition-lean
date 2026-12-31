/-
Le Chen. Square IV.2. A lower price for arbitrary paths and a range and motion estimate for
paths of bounded price. Book, Chapters 16 and 20. Adapted from Shells.Variables, Frame, Slice,
BoxRange, RemoveBox, Motion, Units, Resolution, Bounded.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Action

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

section
open Cell (AxisZ)

/-- All these data will be obtained from the same reader. -/
abbrev Active (D : Setup) (j : ℕ) (X : AxisZ) :=
  Action D.S D.F D.v D.ε D.q D.L D.N j X

structure Frame (D : Setup) (j : ℕ) (X : AxisZ) (T A : ℝ) : Prop where
  act : Active D j X
  ht : D.L ≤ T
  ha : minimumSize D ≤ A
  c : Scope D.S j D.N T A

def Limited (D : Setup) (T A : ℝ) (p : History) :=
  p.anchorCost D.v ≤ A^D.k * D.S.B T

variable {D : Setup} {j : ℕ} {X : AxisZ} {T A : ℝ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma la : D.L ≤ A := (le_max_left _ _).trans f.ha
lemma ht1 : 1 ≤ T := D.unit.trans f.ht
lemma ht0 : 0 < T := zero_lt_one.trans_le f.ht1
lemma hA1 : 1 ≤ A := f.c.ha
lemma hA0 : 0 < A := zero_lt_one.trans_le f.hA1
lemma hA8 : 8 ≤ A := D.simple.trans f.ha
lemma margin : 8+8*D.F.C ≤ A := (le_max_right _ _).trans f.ha
lemma hB1 : 1 ≤ D.S.B T := D.grow _ f.ht
lemma hB : 0 < D.S.B T := zero_lt_one.trans_le f.hB1
lemma hW : 0 < D.S.W T := D.phys.W_pos f.ht0
lemma hW1 : 1 ≤ D.S.W T := one_le_pow₀ f.hB1
lemma cut : Cutting X := f.act.cut
lemma A_power {n m : ℕ} (h : n ≤ m) : A^n ≤ A^m := pow_le_pow_right₀ f.hA1 h
lemma A_one (n : ℕ) : 1 ≤ A^n := one_le_pow₀ f.hA1
lemma A_ex {n : ℕ} (h : n ≤ D.k) : A^n ≤ A^D.k := f.A_power h
lemma lower (o : ZeroOption) :
    Below D.F T D.γ (A^D.N*T) (A^D.N*D.S.W T) D.v D.ε (A^3*D.S.B T) X o :=
  f.act.lower T A f.ht f.la f.c o

lemma lift {B : ℝ} (h : A ≤ B) : Frame D j X T B := by
  have he := pow_le_pow_left₀ f.hA0.le h D.N
  exact ⟨f.act,f.ht,f.ha.trans h,f.c.ht,f.hA1.trans h,
    f.c.small.trans (mul_le_mul_of_nonneg_right he (radius_pos _).le),
    f.c.large.trans (mul_le_mul_of_nonneg_right he f.ht0.le)⟩

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

abbrev fare (D : Setup) (p : History) (a b : Layer) :=
  (p.restrict a b).anchorCost D.v

lemma cost_three (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) (v : ℝ) :
    p.anchorCost v = (p.restrict p.first a).anchorCost v + (p.restrict a b).anchorCost v +
      (p.restrict b p.last).anchorCost v := by
  rw [cost_split hc hp hb v,
    cut_cost hc hp (on_first hp) ha hb ha.2.1 hab v]

namespace Frame
variable (f : Frame D j X T A) (hp : p.Valid X o)
  (t : Fits p T (A^D.N*T)) (box : Framed D T A o p)
include f hp t box

lemma slice (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    (1-D.ε)*D.F.Φ (elapsed a b) (jump p a b) - A^3*D.S.B T ≤ fare D p a b := by
  have ht := fits_sub t ha hb
  have h := f.lower o (p.restrict a b) (cut_valid f.cut hp ha hb hab) ht.1 ht.2.1 ht.2.2
    (cut_box f.cut hp ha hb box)
  have he : (p.restrict a b).finish = p.site b :=
    cut_site f.cut hp ha hb ⟨hab,le_rfl⟩
  rw [he] at h
  have h0 := f.hA0
  have hB := f.hB
  exact (sub_le_sub_left (mul_le_of_le_one_right (by positivity)
    (toll_one f.ht1 D.phys.decay_pos ht.2.2)) _).trans h

lemma slice_floor (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    -(A^3*D.S.B T) ≤ fare D p a b := by
  have h := f.slice hp t box ha hb hab
  have hi := mul_nonneg (show 0 ≤ 1-D.ε by linarith [D.half])
    (D.shape.nonneg (elapsed a b) (jump p a b) (sub_nonneg.mpr (time_mono hab)))
  linarith only [h,hi]

lemma slice_ceiling (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    fare D p a b ≤ p.anchorCost D.v + 2*(A^3*D.S.B T) := by
  rw [cost_three f.cut hp ha hb hab]
  have h₁ := f.slice_floor hp t box (on_first hp) ha ha.2.1
  have h₂ := f.slice_floor hp t box hb (on_last hp) hb.2.2
  unfold fare at *
  linarith only [h₁,h₂]

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma error_small : A^3*D.S.B T ≤ A^D.k*D.S.B T :=
  mul_le_mul_of_nonneg_right (f.A_ex ((by decide : 3 ≤ 8).trans D.k_large)) f.hB.le

lemma narrow (hs : StrongBox D T A o p) : Framed D T A o p :=
  hs.mono (mul_le_mul_of_nonneg_right (f.A_power (le_trans (Nat.le_succ _) D.gap)) f.hW.le)

variable (hp : p.Valid X o) (t : Fits p T (A^D.N*T)) (box : Framed D T A o p)
  (pr : Limited D T A p)
include hp t box pr

lemma slice_price (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    |fare D p a b| ≤ 3*A^D.k*D.S.B T := by
  unfold Limited at pr
  rw [abs_le]
  have hh := f.slice_floor hp t box ha hb hab
  have hu := f.slice_ceiling hp t box ha hb hab
  have hm := f.error_small
  have hn := f.hB
  have ha' := f.hA0
  have he : 0 ≤ A^3*D.S.B T := by positivity
  constructor <;> linarith only [pr,hh,hu,hm,he]

lemma slice_dual (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    D.F.Φ (elapsed a b) (jump p a b) ≤ 8*A^D.k*D.S.B T := by
  have hh := half_price D.shape D.half (sub_nonneg.mpr (time_mono hab))
    (f.slice hp t box ha hb hab)
  linarith only [hh,f.error_small,(abs_le.mp (f.slice_price hp t box pr ha hb hab)).2]

lemma slice_jump (ha : p.On o a) (hb : p.On o b) :
    |jump p a b| ≤ (1+D.F.C*(8*A^D.k))*D.S.W T := by
  have step : ∀ {a b}, p.On o a → p.On o b → a ≤ b →
      |jump p a b| ≤ (1+D.F.C*(8*A^D.k))*D.S.W T := by
    intro a b ha hb hab
    exact (D.linear T f.ht).disp D.phys D.shape f.ht0
      (sub_nonneg.mpr (time_mono hab)) (fits_sub t ha hb).2.2
      (f.slice_dual hp t box pr ha hb hab)
  rcases le_total a b with h|h
  · exact step ha hb h
  · unfold jump
    rw [abs_sub_comm]
    exact step hb ha h

lemma strong (hv : BaseVisit D T A o p) : StrongBox D T A o p := by
  obtain ⟨a,ha,hx⟩ := hv
  intro b hb
  apply from_anchor hx (f.slice_jump hp t box pr ha hb)
  rw [← add_mul,pow_succ]
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  have hn := f.A_one D.k
  linarith only [hn,mul_le_mul_of_nonneg_right f.margin (zero_le_one.trans hn)]

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma time_raise (t : Fits p T (A^D.N*T)) (h : A ≤ B) : Fits p T (B^D.N*T) :=
  fits_mono t (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ f.hA0.le h _) f.ht0.le)

lemma enclose {y : ℝ} (hy : A^D.N*D.S.W T < y) :
    ∃ B : ℝ, A ≤ B ∧ y = B^D.N*D.S.W T := by
  have hw := f.hW
  have hn : D.N ≠ 0 := by have := D.gap; omega
  have h : A^D.N < y/D.S.W T := (lt_div_iff₀ hw).mpr hy
  have hp := (zero_lt_one.trans_le (f.A_one _)).trans h
  let B := (y/D.S.W T)^((D.N:ℝ)⁻¹)
  have he : B^D.N = y/D.S.W T := Real.rpow_inv_natCast_pow hp.le hn
  refine ⟨B,?_,by rw [he,div_mul_cancel₀ _ hw.ne']⟩
  exact le_of_not_gt fun h' => h.not_ge (he.ge.trans
    (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) h'.le D.N))

lemma remove_box (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (hv : BaseVisit D T A o p)
    (h : ∀ B : ℝ, A ≤ B → Framed D T B o p → Limited D T B p) :
    StrongBox D T A o p := by
  suffices hb : Framed D T A o p from f.strong hp t hb (h _ le_rfl hb) hv
  obtain ⟨a,ha,hmax⟩ := farthest hp
  rcases le_or_gt |(p.site a:ℝ)| (A^D.N*D.S.W T) with hsmall|hlarge
  · exact hmax.mono hsmall
  obtain ⟨B,hb,he⟩ := f.enclose hlarge
  have hm : Framed D T B o p := hmax.mono he.le
  have hb' := f.hA8.trans hb
  have hn := pow_lt_pow_right₀ (by linarith : 1 < B)
    (show D.k+1 < D.N from D.gap)
  have strong := (f.lift hb).strong hp (f.time_raise t hb) hm (h B hb hm)
    (BaseVisit.raise hv f.ht0 f.hA0.le hb)
  have h1 : |(p.site a:ℝ)| ≤ B^(D.k+1)*D.S.W T := strong _ ha
  exact ((mul_lt_mul_of_pos_right hn f.hW).not_ge (he.ge.trans h1)).elim

lemma bound (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (hv : BaseVisit D T A o p) (pr : Limited D T A p) :
    StrongBox D T A o p := by
  apply f.remove_box hp t hv
  intro B hb _
  exact le_trans pr (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ f.hA0.le hb _) f.hB.le)

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma price_floor (hp : p.Valid X o) (t : Fits p T (A^D.N*T)) (hv : BaseVisit D T A o p) :
    -(A^3*D.S.B T*toll T D.γ p.duration) ≤ p.anchorCost D.v := by
  have ha := f.hA0
  have hb := f.hB
  have ht := f.ht0
  have hi : 0 ≤ A^3*D.S.B T*toll T D.γ p.duration := by unfold toll; positivity
  rcases le_total 0 (p.anchorCost D.v) with h|h
  · exact (neg_nonpos.mpr hi).trans h
  have hs := f.bound hp t hv (h.trans (by positivity : 0 ≤ A^D.k*D.S.B T))
  have hl := f.lower o p hp t.1 t.2.1 t.2.2 (f.narrow hs)
  have hn : 0 ≤ p.duration := sub_nonneg.mpr (time_mono hp.2.2.1)
  have hpos := mul_nonneg (by linarith [D.half] : 0 ≤ 1-D.ε)
    (D.shape.nonneg _ ((p.finish:ℝ)-p.start) hn)
  linarith only [hpos,hl]

lemma pos_margin : 1 + D.F.C * (8*A^D.k) ≤ A^(D.k+1) := by
  rw [pow_succ]
  have h := f.A_one D.k
  linarith only [h,mul_le_mul_of_nonneg_right f.margin (zero_le_one.trans h)]

lemma motion (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (bx : Framed D T A o p) (pr : Limited D T A p)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b)
    (hu : D.L ≤ u) (hu' : u ≤ T) (hh : elapsed a b ≤ u) :
    |jump p a b| ≤ A^(D.k+1)*D.S.B T*D.S.B u := by
  have hu0 := zero_lt_one.trans_le (D.unit.trans hu)
  have hb' := D.phys.pos _ hu0
  have hl := f.slice_dual hp t bx pr ha hb hab
  have h1 := (D.linear u hu).disp (L:=8*A^D.k*D.S.B T/D.S.B u) D.phys D.shape hu0
    (sub_nonneg.mpr (time_mono hab)) hh (by rw [div_mul_cancel₀ _ hb'.ne']; exact hl)
  have h2 := D.phys.mono (mem_Ioi.mpr hu0) (mem_Ioi.mpr f.ht0) hu'
  refine h1.trans ?_
  change (1+_)*D.S.B u^2 ≤ _
  rw [pow_two,← mul_assoc,add_mul,one_mul,mul_assoc D.F.C, div_mul_cancel₀ _ hb'.ne']
  apply mul_le_mul_of_nonneg_right _ hb'.le
  linarith only [h2,mul_le_mul_of_nonneg_right f.pos_margin f.hB.le]

end Frame

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

/-- The large duration T for the estimates can exceed the radius r.
R bounds both their ratio and the reserve A. -/
structure Measuring (D : Setup) (j : ℕ) (X : AxisZ) (T A R : ℝ) : Prop
    extends Frame D j X T A where
  large : D.L ≤ radius j
  lo : radius j ≤ T
  hi : T ≤ R*radius j
  cap : A ≤ R

namespace Measuring
variable (f : Measuring D j X T A R)
include f

lemma R1 : 1 ≤ R := f.hA1.trans f.cap
lemma R0 : 0 < R := f.hA0.trans_le f.cap
lemma r0 : 0 < radius j := zero_lt_one.trans_le (D.unit.trans f.large)
lemma br : 0 < D.S.B (radius j) := D.phys.pos _ f.r0
lemma W : 0 < D.S.W (radius j) := D.phys.W_pos f.r0

lemma W_le : D.S.W T ≤ R * D.S.W (radius j) :=
  (D.phys.upperWidth (D.threshold.trans f.large) f.lo).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ f.r0).mpr f.hi) f.W.le)

lemma B_le : D.S.B T ≤ R * D.S.B (radius j) := by
  have h := (D.phys.ratios _ _ (D.threshold.trans f.large) f.lo).2.2
  have hs : Real.sqrt (T/radius j) ≤ R := Real.sqrt_le_iff.mpr
    ⟨f.R0.le,((div_le_iff₀ f.r0).mpr f.hi).trans (by nlinarith [f.R1])⟩
  exact (div_le_iff₀ f.br).mp (h.trans hs)

lemma translate {x y : ℝ} (hy : 0 < y) (hx : x ≤ R*y) :
    A^(D.k+1)*x ≤ account D R*y := by
  refine (mul_le_mul_of_nonneg_left hx (pow_nonneg f.hA0.le _)).trans ?_
  rw [account,pow_succ R (D.k+1),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ f.hA0.le f.cap _) f.R0.le) hy.le

lemma size : A^(D.k+1)*D.S.W T ≤ account D R * D.S.W (radius j) :=
  f.translate f.W f.W_le

lemma price : A^(D.k+1)*D.S.B T ≤ account D R * D.S.B (radius j) :=
  f.translate f.br f.B_le

lemma cost : 3*A^D.k*D.S.B T ≤ account D R * D.S.B (radius j) := by
  refine (mul_le_mul_of_nonneg_right ?_ f.hB.le).trans f.price
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [f.hA8]) (pow_nonneg f.hA0.le _)

lemma err : A^3*D.S.B T ≤ account D R * D.S.B (radius j) :=
  (mul_le_mul_of_nonneg_right (f.A_power (by have := D.k_large; omega : 3 ≤ D.k+1)) f.hB.le).trans
    f.price

end Measuring

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {δ η : ℝ}

namespace Measuring
variable (f : Measuring D j X T A R) (res : Resolution D R δ η)
  (big : D.L ≤ δ*radius j)
include f res big

lemma toll_small (hh : h ≤ δ*radius j) :
    toll T D.γ h ≤ δ^D.γ := by
  have ht := f.ht0
  apply Real.rpow_le_rpow (by positivity) _ D.phys.decay_pos.le
  exact (div_le_iff₀ ht).mpr
    ((max_le (D.unit.trans big) hh).trans (mul_le_mul_of_nonneg_left f.lo res.pos.le))

lemma B_small : D.S.B (δ*radius j) ≤ D.S.R * δ^D.γ * D.S.B (radius j) := by
  have hs := D.phys.contract (D.threshold.trans big)
    (mul_le_of_le_one_left f.r0.le res.one)
  rw [mul_div_cancel_right₀ _ f.r0.ne'] at hs
  have hg : D.γ ≤ D.S.a := by unfold Setup.γ decayPower; linarith [D.phys.a_pos]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge res.pos res.one hg)
      D.phys.R_pos.le) f.br.le)

lemma error_small (hh : h ≤ δ*radius j) :
    A^3*D.S.B T*toll T D.γ h ≤ η*D.S.B (radius j) := by
  have ht := f.ht0
  have ha := f.R0
  have hb := f.br
  have ih := mul_le_mul f.err (f.toll_small res big hh)
    (show 0 ≤ toll T D.γ h by unfold toll; positivity)
    (mul_nonneg (pow_nonneg ha.le _) hb.le)
  have hr : account D R * δ^D.γ ≤ η := by
    have he : 0 ≤ account D R := pow_nonneg ha.le _
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he D.phys.R_ge)
      (Real.rpow_nonneg res.pos.le _)).trans res.bound
  linarith only [ih,mul_le_mul_of_nonneg_right hr hb.le]

lemma excursion_small :
    A^(D.k+1)*D.S.B T*D.S.B (δ*radius j) ≤ η*D.S.W (radius j) := by
  have hp := D.phys.pos _ (zero_lt_one.trans_le (D.unit.trans big))
  have h := mul_le_mul f.price (f.B_small res big) hp.le
    (mul_nonneg (pow_nonneg f.R0.le _) f.br.le)
  have hm := mul_le_mul_of_nonneg_right res.bound (sq_nonneg (D.S.B (radius j)))
  change _ ≤ η*(D.S.B (radius j))^2
  linarith only [h,hm]

end Measuring

end

section
open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {δ η K H U : ℝ}

namespace Measuring
variable (f : Measuring D j X T A R)
include f

lemma near_width (hk : K ≤ A) :
    K*D.S.W (radius j) ≤ A^D.k*D.S.W T := by
  have hi : A ≤ A^D.k :=
    (pow_one A).symm.le.trans (f.A_power ((by decide : 1 ≤ 8).trans D.k_large))
  exact mul_le_mul (hk.trans hi) (D.phys.W_mono f.r0 f.lo) f.W.le (zero_le_one.trans (f.A_one _))

lemma near_height (hu : U ≤ A) :
    U*D.S.B (radius j) ≤ A^D.k*D.S.B T := by
  have hi : A ≤ A^D.k :=
    (pow_one A).symm.le.trans (f.A_power ((by decide : 1 ≤ 8).trans D.k_large))
  exact mul_le_mul (hu.trans hi)
    (D.phys.mono (mem_Ioi.mpr f.r0) (mem_Ioi.mpr f.ht0) f.lo)
    f.br.le (zero_le_one.trans (f.A_one _))

variable (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
include res big

lemma control (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (hs : StrongBox D T A o p) (pr : Limited D T A p) (window : ℝ) :
    Controlled p o D.v window (account D R*D.S.W (radius j)) (account D R*D.S.B (radius j))
      (δ*radius j) (η*D.S.W (radius j)) := by
  refine ⟨fun a ha _ => hs.mono f.size _ ha,?_⟩
  intro a b ha hb hab _ _
  refine ⟨(f.slice_price hp t (f.narrow hs) pr ha hb hab).trans f.cost,?_⟩
  intro hh
  have hl := (mul_le_of_le_one_left f.r0.le res.one).trans f.lo
  exact (f.motion hp t (f.narrow hs) pr ha hb hab big hl hh).trans (f.excursion_small res big)

theorem bounded (hk : K ≤ A) (hu : U ≤ A) (hh : 2*(H*radius j) ≤ T) (o : ZeroOption) :
    BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K U (account D R) δ η := by
  intro p hp ha hb hnear
  have ht := f.ht0
  have hfit := near_fits ha hb hh (show H*radius j ≤ A^D.N*T from
    (by linarith : H*radius j ≤ T).trans (le_mul_of_one_le_left ht.le (f.A_one _)))
  have hv := (endpoint_anchor hp hnear).mono (f.near_width hk)
  have hl := f.price_floor hp hfit hv
  have hu' := toll_one f.ht1 D.phys.decay_pos hfit.2.2
  have he : 0 ≤ A^3*D.S.B T := mul_nonneg (pow_nonneg f.hA0.le _) f.hB.le
  refine ⟨(neg_le_neg ((mul_le_of_le_one_right he hu').trans f.err)).trans hl,
    fun hd => (neg_le_neg (f.error_small res big hd)).trans hl,?_⟩
  intro hprice
  have pr := hprice.trans (f.near_height hu)
  exact f.control res big hp hfit (f.bound hp hfit hv pr) pr _

end Measuring

lemma measure_at (act : Active D j X) (large : D.L ≤ radius j)
    (ha : minimumSize D ≤ A) (lo : radius j ≤ T)
    (hi : T ≤ A*radius j) (hR : A ≤ R) : Measuring D j X T A R := by
  have ha' := D.caps ha
  have ha1 : 1 ≤ A := by linarith [D.simple]
  have ht := large.trans lo
  have H := D.threshold.trans ht
  have hr := radius_pos j
  have hA := ha'.1.trans ha'.2
  refine ⟨⟨act,ht,ha,H,ha1,hi.trans (mul_le_mul_of_nonneg_right hA hr.le),
    lo.trans (le_mul_of_one_le_left (hr.trans_le lo).le (one_le_pow₀ ha1))⟩,large,lo,?_,hR⟩
  exact hi.trans (mul_le_mul_of_nonneg_right hR hr.le)

theorem bounded_at (act : Active D j X) (large : D.L ≤ radius j)
    (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
    (hr : minimumSize D ≤ R) (hH : 1 ≤ H) (hh : 2*H ≤ R) (hk : K ≤ R) (hu : U ≤ R)
    (o : ZeroOption) :
    BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K U (account D R) δ η := by
  have hi : radius j ≤ R*radius j :=
    le_mul_of_one_le_left (radius_pos _).le (by linarith)
  have f := measure_at act large hr hi le_rfl le_rfl
  apply f.bounded res big hk hu _ o
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (radius_pos _).le

end

end TetrominoDeposition.Shells.Variables.Square
