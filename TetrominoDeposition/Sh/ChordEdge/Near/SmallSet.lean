/- Le Chen. P:sh-chord, B3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.NearTarget
public import TetrominoDeposition.Sh.ReachTail
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.Near
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

lemma small_set {X : Ω → ℝ} {a d : ℝ} {E : Set Ω} (hd : 0 < d) (ha : 0 < a)
    (hE : MeasurableSet E) (hprob : P.real E ≤ d^2)
    (hx : MemLp X 2 P) (hx2 : (∫ ω, (X ω)^2 ∂P) ≤ a^2) :
    (∫ ω, E.indicator X ω ∂P) ≤ d*a := by
  have i₁ := (hx.integrable one_le_two).indicator hE
  have i₂ : Integrable (fun ω => (X ω)^2) P := hx.integrable_sq
  have i₃ : Integrable (E.indicator (1 : Ω → ℝ)) P := (integrable_const _).indicator hE
  have h : (∫ ω, 2*d*a * E.indicator X ω ∂P) ≤
      ∫ ω, d^2 * (X ω)^2 + a^2 * E.indicator 1 ω ∂P := by
    refine integral_mono (i₁.const_mul _) ((i₂.const_mul _).add (i₃.const_mul _)) ?_
    intro ω
    by_cases hω : ω ∈ E
    · simp only [indicator_of_mem hω, Pi.one_apply]
      linarith only [sq_nonneg (d * X ω - a)]
    · simp only [indicator_of_notMem hω, mul_zero, add_zero]
      positivity
  rw [integral_const_mul, integral_add (i₂.const_mul _) (i₃.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator_one hE] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*d*a by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left hx2 (sq_nonneg d),
    mul_le_mul_of_nonneg_left hprob (sq_nonneg a)]

lemma small_high {X : Ω → ℝ} {a d : ℝ} {E : Set Ω} (hd : 0 < d) (ha : 0 < a)
    (hE : MeasurableSet E) (hprob : P.real E ≤ d^2)
    (hx : MemLp X 80 P) (hx80 : (eLpNorm X 80 P).toReal ≤ a) :
    (∫ ω, E.indicator X ω ∂P) ≤ d*a := by
  have hp : (2 : ℝ≥0∞) ≤ 80 := by norm_num
  have h2 := hx.mono_exponent hp
  apply small_set hd ha hE hprob h2
  have h : lpNorm X 2 P ≤ a :=
    (ENNReal.toReal_mono hx.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)).trans hx80
  have hsq : lpNorm X 2 P ^ 2 ≤ a^2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    h2.aestronglyMeasurable, ENNReal.toReal_ofNat] at hsq
  simp only [Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] at hsq
  rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq

lemma left_error (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) {r d : ℝ} {E : Set Ω}
    (hr : 1 ≤ r) (hd : 0 < d) (hE : MeasurableSet E) (hp : P.real E ≤ d^2) :
    let R := fun ω => (chordLeft (N ω) (B ω) (chordTime μ r) 0 : ℝ)
    Integrable R P ∧ (∫ ω, E.indicator R ω ∂P) ≤ d*(3*r) := by
  obtain ⟨h2,hm,hv,_⟩ := Reach.reach_bounds hμ hc (show 0 < r by linarith) 0
    (R := chordLeft) (by simp)
  refine ⟨h2.integrable one_le_two,small_set hd (by linarith) hE hp h2 ?_⟩
  rw [variance_eq_sub h2, hm] at hv
  simp only [Pi.pow_def] at hv
  nlinarith

end TetrominoDeposition.Sh.ChordEdge.Near
