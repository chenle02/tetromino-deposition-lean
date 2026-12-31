/-
Le Chen. P:sh-chord A3, Chapter 20. Choose the cutoff before K, ζ and the relevant tilt. The
drift and speed bounds use both endpoints of the slope interval. Adapted from Cell/RangeFrame,
RangeCutoff, WindowFrame and RangeVelocity.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Width

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

structure WindowData (H : TailParameters) (v : ℝ → ℝ)
    (a b T R A r q L D h : ℝ) : Prop where
  ord : RangeOrder H q R A
  convex : ConvexOn ℝ univ v
  slope : |b| < a
  time : 1 ≤ T
  duration : 1 ≤ L
  length : L ≤ 2*T
  ceiling : 2*T ≤ tp T 1002
  height : tp T 499 ≤ h
  heightHi : h ≤ tp T 502
  equation : h = r*envelope H v a b L h
  widthLo : 1 ≤ width v a L b h
  widthHi : width v a L b h ≤ 2*D
  widthRatio : D ≤ R*width v a L b h
  bigD : 1 ≤ D
  strip : R^8*D+2 ≤ T^2
  level : 1 ≤ r
  levelHi : r ≤ T
  period : R^((12020:ℝ)) ≤ T
  margin : T^(-(1:ℝ)/2000) ≤ edgeDist a b
  tiny : R ≤ T^((1:ℝ)/2000)
  minSite : a ≤ tp T 480
  drift : max (leftRate v a) (mirrorRate v a) ≤ D
  velocity : max (v a) (v (-a)) ≤ tp T 248

lemma WindowData.width (hf : WindowData H v a b T R A r q L D h) :
    R^8*D ≤ R^9*width v a L b h :=
  (mul_le_mul_of_nonneg_left hf.widthRatio (by positivity)).trans_eq (by ring)

lemma WindowData.edge (hf : WindowData H v a b T R A r q L D h)
    (hw : rangeSlope v a b L h R w) : tp T (-3) ≤ edgeDist a w := by
  have ht := zero_lt_one.trans_le hf.time
  have hr := zero_lt_one.trans_le hf.ord.period
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < R^5)).mp
    (le_trans ?_ (hf.margin.trans hw.2.1))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hf.tiny 5)
    (tp_pos hf.time _).le).trans_eq ?_
  unfold tp
  rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_add ht]
  norm_num

structure Cutoff (v : ℝ → ℝ) (a R T : ℝ) : Prop where
  time : 1 ≤ T
  ceiling : 2*T ≤ tp T 1002
  period : R^((12020:ℝ)) ≤ T
  tiny : R ≤ T^((1:ℝ)/2000)
  minSite : a ≤ tp T 480
  drift : max (leftRate v a) (mirrorRate v a)*a ≤ tp T 499
  velocity : max (v a) (v (-a)) ≤ tp T 248
  strip : R^8*((2*|leftRate v a + mirrorRate v a|+2)*T)+2 ≤ T^2

lemma cutoff (v : ℝ → ℝ) (a R : ℝ) : ∀ᶠ T : ℝ in atTop, Cutoff v a R T := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tp_absorb (by norm_num : (1000:ℝ) < 1002) 2,
    eventually_ge_atTop (R^((12020:ℝ))),
    tp_grows (by norm_num : (0:ℝ) < 1/2) R,
    tp_grows (by norm_num : (0:ℝ) < 480) a,
    tp_grows (by norm_num : (0:ℝ) < 499) (max (leftRate v a) (mirrorRate v a)*a),
    tp_grows (by norm_num : (0:ℝ) < 248) (max (v a) (v (-a))),
    eventually_ge_atTop (R^8*(2*|leftRate v a + mirrorRate v a|+2)+2)] with T ht h₁ h₂ h₃ h₄ hm h₅ h₆
  rw [show tp T 1000 = T by norm_num [tp]] at h₁
  rw [tp,show ((1:ℝ)/2)/1000 = 1/2000 by norm_num] at h₃
  refine ⟨ht,h₁,h₂,h₃,h₄,hm,h₅,?_⟩
  linarith only [ht,mul_le_mul_of_nonneg_right h₆ (zero_le_one.trans ht)]

lemma window_data {K ζ : ℝ} (hv : ConvexOn ℝ univ v)
    (hX : 2040000 ≤ X) (hK : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (ht : Cutoff v a (periodRatio X) T)
    (hu : Relevant (powers X K ζ) v a b T r)
    (hs : L ∈ Icc (T/periodRatio X) (2*T)) :
    let H := powers X K ζ
    WindowData H v a b T (periodRatio X) (base X) r (momentOrder X) L
      (widthScale H v a b T r) (heightScale H v a b L r) := by
  intro H
  have ho := range_order hX hK hz hz'
  have h₀ : 204000 ≤ X := by linarith
  have hb := hu.1
  have hr := hu.2.2.1
  have ha := (abs_nonneg b).trans_lt hb
  have hR : 2 ≤ periodRatio X := by linarith only [ho.ratio]
  have hd : H.δ ≤ 1/10000 := delta_small h₀
  have h₃ := Real.rpow_le_rpow_of_exponent_le ht.time (rho_exponent (K:=K) (ζ:=ζ) h₀)
  have h₄ := relevant_distance_of_convex ho.valid hv ht.time hu
  have h₅ (Z : ℝ) (hm : Z ∈ Icc (T/periodRatio X) (2*T)) :=
    numerical_height_of_convex ho.valid hd hv ht.time hu hR ht.tiny hm
  have h₆ (Z : ℝ) (hm : Z ∈ Icc (T/periodRatio X) (2*T)) :=
    numerical_width_of_convex ho.valid hd hv ht.time hu hR ht.tiny hm (h₃.trans h₄)
  have hL := window_time ht.time hR ht.tiny hs
  have hT : T ∈ Icc (T/periodRatio X) (2*T) :=
    ⟨div_le_self (zero_le_one.trans ht.time) ho.period,by linarith [ht.time]⟩
  have hw (Z : ℝ) (hm : Z ∈ Icc (T/periodRatio X) (2*T)) :
      1 ≤ widthScale H v a b Z r := by
    refine le_trans ((one_le_div ha).mpr ?_) (h₆ Z hm).1
    exact ht.minSite.trans ((tp_mono ht.time (by norm_num : (480:ℝ) ≤ 499)).trans (h₅ Z hm).1)
  have h₇ := range_ratios_of_convex hv ho.valid hb hr ht.time ho.period hL hs
  refine ⟨ho,hv,hb,ht.time,hL,hs.2,ht.ceiling,(h₅ L hs).1,(h₅ L hs).2,
    (Slope.scale_solution ho.valid hv hb hL hr).2,hw _ hs,h₇.1,h₇.2,hw _ hT,?_,hr,?_,
    ht.period,h₃.trans h₄,ht.tiny,ht.minSite,?_,ht.velocity⟩
  · exact (add_le_add_left (mul_le_mul_of_nonneg_left (h₆ T hT).2
      (by positivity : 0 ≤ (periodRatio X)^8)) _).trans ht.strip
  · refine hu.2.2.2.trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le ht.time
      (by linarith only [hd] : 4*H.δ ≤ 1)).trans_eq (Real.rpow_one _)
  exact ((le_div_iff₀ ha).mpr (ht.drift.trans (h₅ T hT).1)).trans (h₆ T hT).1

/-- The supporting speed need not be bounded by one in physical time.
The width at T eventually dominates the two outward slopes. -/
lemma support_le_width (hf : WindowData H v a b T R A r q L D h)
    (hs : supportedAt v b ν) : |ν| ≤ D := by
  have hv := hf.convex
  have hb := abs_lt.mp hf.slope
  have h₁ := left_support hv a b
  have h₂ := left_support (Slope.mirror_convex hv) a (-b)
  simp only [neg_neg] at h₂
  have hr : ν ≤ leftRate v a := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hb.2)).mp
    linarith only [h₁,hs a]
  have hl : -ν ≤ mirrorRate v a := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hb.1)).mp
    unfold mirrorRate
    linarith only [h₂,hs (-a)]
  exact (abs_le.mpr ⟨neg_le.mp (hl.trans (le_max_right _ _)),hr.trans (le_max_left _ _)⟩).trans
    hf.drift

lemma tolerance_window (hf : WindowData H v a b T R A r q L D h)
    (hw : |w| < a) (hl : 1 ≤ X) (hu : X ≤ L) :
    v w ≤ pieceTolerance L (A*h) X := by
  have hw' := abs_lt.mp hw
  have h₁ : v w ≤ max (v a) (v (-a)) := by
    rcases le_total 0 (leftRate v w) with h|h
    · refine le_max_of_le_left ?_
      linarith only [left_support hf.convex w a,mul_nonneg (sub_pos.mpr hw'.2).le h]
    refine le_max_of_le_right ?_
    linarith only [left_support hf.convex w (-a),
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hw'.1.le) h]
  have h₂ := strip_lower hf.time hl hu (hf.length.trans hf.ceiling) hf.height hf.ord.big
  exact h₁.trans (hf.velocity.trans ((le_mul_of_one_le_right (tp_pos hf.time _).le
    (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4))).trans h₂))

end TetrominoDeposition.Sh.Link.MarkRanges
