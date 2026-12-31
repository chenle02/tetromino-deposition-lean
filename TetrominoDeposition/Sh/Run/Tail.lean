/-
Le Chen. P:sh-chord A2, Chapter 20. Convert the normalized K2b estimates to the tests at
physical durations.
-/
module

public import TetrominoDeposition.Sh.Speed.Target
public import TetrominoDeposition.Sh.Run.Tests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Run

open Graphical Cell Cell.Chord

open scoped Topology

variable {T s q C c : ℝ}

lemma tp_le_time (ht : 1 ≤ T) {a : ℝ} (ha : a ≤ 1000) : tp T a ≤ T := by
  simpa [tp] using tp_mono ht ha

lemma bias (ht : 1 ≤ T) (hl : Real.log T ≤ tp T 1) (hs : 0 ≤ s)
    (he : 2+s ≤ tp T 802) (hc : C ≤ tp T 1) :
    C * Real.sqrt ((1+s)*Real.log (2+s)) ≤ tp T 406 := by
  have hlog := (Real.log_le_log (by positivity : 0 < 2+s)
    (he.trans (tp_le_time ht (by norm_num)))).trans hl
  have hroot : Real.sqrt ((1+s)*Real.log (2+s)) ≤ tp T 402 := by
    refine Real.sqrt_le_iff.mpr ⟨(tp_pos ht _).le,?_⟩
    refine (mul_le_mul (show 1+s ≤ tp T 802 by linarith) hlog
      (Real.log_nonneg (by linarith)) (tp_pos ht _).le).trans ?_
    rw [sq,tp_mul ht,tp_mul ht]
    exact tp_mono ht (by norm_num)
  refine (mul_le_mul hc hroot (Real.sqrt_nonneg _) (tp_pos ht _).le).trans ?_
  rw [tp_mul ht]
  exact tp_mono ht (by norm_num)

lemma rare (ht : 1 ≤ T) (hl : Real.log T ≤ tp T 1) (hs : 0 ≤ s)
    (he : 2+s ≤ tp T 802) (hC : C ≤ tp T 1) (hc : 0 < c)
    (hq : 8 ≤ q) (hdecay : (20*q+1)*tp T 1 ≤ c*tp T 10) :
    C * Real.exp (-(c * min (tp T 406 ^ 2 / (1+s)) (tp T 406))) ≤ T^(-20*q) := by
  have hmin : tp T 10 ≤ min (tp T 406 ^ 2 / (1+s)) (tp T 406) := by
    refine le_min ((le_div_iff₀ (by positivity : 0 < 1+s)).mpr ?_) (tp_mono ht (by norm_num))
    refine (mul_le_mul_of_nonneg_left (show 1+s ≤ tp T 802 by linarith)
      (tp_pos ht 10).le).trans ?_
    rw [sq,tp_mul ht,tp_mul ht]
    exact tp_mono ht (by norm_num)
  have hd := (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 20*q+1)).trans
    (hdecay.trans (mul_le_mul_of_nonneg_left hmin hc.le))
  refine (mul_le_mul (hC.trans (tp_le_time ht (by norm_num))) (Real.exp_le_exp.mpr
    (neg_le_neg hd)) (Real.exp_pos _).le (zero_le_one.trans ht)).trans_eq ?_
  have ht' := zero_lt_one.trans_le ht
  rw [Real.rpow_def_of_pos ht']
  conv_lhs => lhs; rw [← Real.exp_log ht']
  rw [← Real.exp_add]
  congr 1
  ring

lemma depth_rare (ht : 1 ≤ T) (hl : Real.log T ≤ tp T 1)
    (hq : 8 ≤ q) (hd : 20*q*tp T 1 ≤ tp T 420) :
    Real.exp (-tp T 420) ≤ T^(-20*q) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le ht),Real.exp_le_exp]
  linarith only [hd,mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 20*q)]

/-- On the entire physical range of used durations, one tilt at one site. -/
lemma tests.{w} (h : Speed.Comparison.{w}) {μ : Measure Mark} [IsProbabilityMeasure μ]
    (ha : 0 < chordClock μ) {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Marks} (hc : Inputs μ P N M)
    {V : ℝ} (hV : 1 < V) (hq : 8 ≤ q) :
    ∀ᶠ T : ℝ in atTop, Tests P N M V (tp T (-4)*tp T 411) (tp T 801) (T^(-20*q)) := by
  obtain ⟨C,c,_,hc',hh⟩ := h μ ha (V+1) (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℝ),log_below_tp,
    tp_grows (by norm_num : (0:ℝ) < 1) C,
    tp_absorb (by norm_num : (801:ℝ) < 802) (2+chordClock μ),
    tp_absorb (by norm_num : (406:ℝ) < 407) 2,
    tp_shrink (by norm_num : (1:ℝ) < 10) (20*q+1) hc'] with T ht hl hC htime hsep hd
  intro d hd₁ hd₂ u hu y
  let s := chordClock μ * (d:ℝ)
  have hs : 0 ≤ s := mul_nonneg ha.le d.2
  have he : 2+s ≤ tp T 802 := by
    unfold s
    linarith only [hd₁,hd₂,htime,mul_le_mul_of_nonneg_left hd₂ ha.le]
  have htime' : chordTime μ s = d := by
    rw [chordTime,show s / chordClock μ = (d:ℝ) from mul_div_cancel_left₀ _ ha.ne']
    simp
  have heq : s * chordSpeed μ P N M u = (d:ℝ)*velocity P N M u := by
    unfold s chordSpeed
    field_simp
  have hX : chordScore μ N M s u y = scoreFromZero N M .output u y d := by
    ext ω
    rw [chordScore,htime']
  have hc₀ := hh Ω P N M hc s hs u hu y
  dsimp only at hc₀
  rw [hX,heq] at hc₀
  obtain ⟨_,hlo,hhi,htail⟩ := hc₀
  have hb := hhi.trans (bias ht hl hs he hC)
  refine (measureReal_mono ?_).trans
    ((htail _ (tp_pos ht 406).le).trans (rare ht hl hs he hC hc' hq hd))
  intro ω hω
  simp only [mem_ofPred_eq,tp_mul ht,show (-4:ℝ)+411 = 407 by norm_num] at hω ⊢
  by_contra! hsmall
  rw [abs_lt] at hsmall
  rcases lt_abs.mp hω with hω|hω <;> linarith only [hsmall.1,hsmall.2,hlo,hb,hω,hsep]

end TetrominoDeposition.Sh.Link.Run
