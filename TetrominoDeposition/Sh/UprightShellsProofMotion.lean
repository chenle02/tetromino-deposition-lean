/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Eliminating the box
restriction and estimating motion. Adapted from Shells.Variables, modules RemoveBox, Motion,
Units.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofSlices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section RemoveBox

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

end RemoveBox

section Motion

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma price_floor (hp : p.Valid X o) (t : Fits p T (A^D.N*T)) (hv : BaseVisit D T A o p) :
    -(A^3*D.S.B T*toll T D.γ p.duration) ≤ p.uprightCost D.v := by
  have ha := f.hA0
  have hb := f.hB
  have ht := f.ht0
  have hi : 0 ≤ A^3*D.S.B T*toll T D.γ p.duration := by unfold toll; positivity
  rcases le_total 0 (p.uprightCost D.v) with h|h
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

end Motion

section Units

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

end Units

end TetrominoDeposition.Shells.Variables.BarSwap
