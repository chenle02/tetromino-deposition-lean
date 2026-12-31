/-
T:line-variance. From the multiplier to a bound for every initial sum of slopes. Book,
Chapters 8 and 12. The only external hypothesis is the B2 drift clause.
-/
module

public import TetrominoDeposition.LineVariance.MeanSlopeStep
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

namespace MeanSlope

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {θ : ℝ}

/-- Exponentiate the one-step bound before iterating. This works for
a signed tilt because the old moment is nonnegative. -/
private lemma iterate (hL : 9 ≤ L) (hθ : |θ| = Real.sqrt (interactionMass μ) / 4)
    (x : ZMod L) (n : ℕ) :
    laplace L μ θ (fun h => h x) n ≤
      Real.exp ((θ * verticalRate μ + interactionMass μ + 15 * interactionWidth μ / 2) *
        ((n : ℝ) / L)) := by
  let Q := θ * verticalRate μ + interactionMass μ + 15 * interactionWidth μ / 2
  induction n with
  | zero => simp [laplace, run]
  | succ n ih =>
    refine (countExpStep L hL μ θ hθ n x).trans ?_
    have he : 1 + Q / L ≤ Real.exp (Q / L) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (mul_le_mul he ih (column_nonneg L μ n θ x) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, Nat.cast_succ]
    unfold Q
    congr 1
    ring

lemma centered : CountCenteredExp := by
  intro L _ hL μ _ θ hθ n x t
  let a := θ * (verticalRate μ * t)
  have he : laplace L μ θ (fun h => h x - verticalRate μ * t) n =
      Real.exp (-a) * laplace L μ θ (fun h => h x) n := by
    unfold laplace
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [a]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (iterate hL hθ x n) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  unfold a t
  congr 1
  ring

/-- Jensen at the positive tilt, with centering at the fixed count. -/
lemma mean_bound : CountMeanBound := by
  intro L _ hL μ _ hp n p W t b
  let θ := Real.sqrt p / 4
  have hθ : 0 < θ := by unfold θ p; positivity
  have hW : p ≤ W := mass_le_width μ
  have ht : 0 ≤ t := by unfold t; positivity
  constructor
  · let X := fun u : Fin n → Letter L =>
      run (List.ofFn u) 0 0 - verticalRate μ * t
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
      (show Integrable (fun u => θ * X u) (wordLaw L μ n) from Integrable.of_finite)
      Integrable.of_finite
    have hm := Real.exp_le_exp.mp (hj.trans (centered L hL μ θ (abs_of_pos hθ) n 0))
    unfold X at hm
    rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul] at hm
    apply (le_div_iff₀ hθ).mpr
    rw [mul_comm]
    exact hm
  · have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
    unfold b
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    linarith only [mul_le_mul_of_nonneg_right hW ht]

private lemma sum_drift (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] (n : ℕ) :
    (∑ j ∈ Finset.range n, excessDrift L μ j) =
      (L : ℝ) * (expectedHeight L μ n - verticalRate μ * ((n : ℝ) / L)) := by
  have h0 : expectedHeight L μ 0 = 0 := by simp [expectedHeight, run]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  unfold excessDrift
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub, h0,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Only the lower half of B2 is needed. All counts in the sum are
the counts before insertion, starting at zero. -/
lemma slope_sum (drift : DriftBounds) : SlopeSumBound := by
  intro L _ hL μ _ hp n
  have hw := hp.trans_le (mass_le_width μ)
  have hpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hm := (mean_bound L hL μ hp n).1.trans (mean_bound L hL μ hp n).2
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun j _ => (drift L hL μ j).1
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_drift] at hsum
  apply (mul_le_mul_iff_right₀ hw).mp
  calc
    _ ≤ 2 * ((L : ℝ) * (expectedHeight L μ n - verticalRate μ * ((n : ℝ) / L))) := by
      linarith only [hsum]
    _ ≤ 2 * ((L : ℝ) * (34 * interactionWidth μ * ((n : ℝ) / L) /
        Real.sqrt (interactionMass μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hpos.le) (by norm_num)
    _ = _ := by
      have hs := Real.sqrt_pos.mpr hp
      field_simp
      ring

end MeanSlope

/-- Fixed-count exponential moments for either sign and the initial slope sum. -/
theorem meanSlopeBounds : MeanSlopeBounds :=
  ⟨catalogueCost, countExpStep, MeanSlope.centered, MeanSlope.mean_bound, MeanSlope.slope_sum⟩

end TetrominoDeposition.LineVariance
