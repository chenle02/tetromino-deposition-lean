/-
Le Chen. T:width-classification, one increment at a fixed site. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassificationTarget
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.FiniteRing.Width

open Graphical TetrominoDeposition.Ring

def delta {L : ℕ} (x : ZMod L) (a : Letter L) : ℝ :=
  if a.1 = x then (pieceHeight a.2 : ℝ) else 0

lemma second_pos (μ : Measure Mark) [IsProbabilityMeasure μ] : 0 < heightMoment μ 2 := by
  refine lt_of_lt_of_le (b := ∫ _g : Mark, (1 : ℝ) ∂μ) ?_ ?_
  · rw [integral_const, probReal_univ, one_smul]
    exact zero_lt_one
  · unfold heightMoment
    refine integral_mono Integrable.of_finite Integrable.of_finite (fun g => ?_)
    have hh : 1 ≤ (pieceHeight g : ℝ) := by
      exact_mod_cast (show 1 ≤ pieceHeight g by unfold pieceHeight; omega)
    exact one_le_pow₀ hh

/-- The anchor average of any function of the hit indicator. -/
private lemma average {L : ℕ} [NeZero L] (x : ZMod L) (φ : ℝ → ℝ) :
    (∫ y, φ (if y = x then 1 else 0) ∂uniformOn (univ : Set (ZMod L))) =
      φ 0 + 1 / (L : ℝ) * (φ 1 - φ 0) := by
  have e (y : ZMod L) : φ (if y = x then 1 else 0) =
      φ 0 + ({x} : Set (ZMod L)).indicator (fun _ => φ 1 - φ 0) y := by
    by_cases h : y = x
    · rw [ite_eq_left h, indicator_of_mem (mem_singleton_iff.mpr h)]
      ring
    · simp [h]
  simp_rw [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_indicator_const _ (measurableSet_singleton x),
    smul_eq_mul, measureReal_def, uniformOn_univ, Measure.count_singleton, ZMod.card,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

lemma moments {L : ℕ} [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] (x : ZMod L) :
    (∫ a, delta x a ∂letterLaw L μ) = heightMoment μ 1 / L ∧
    (∫ a, delta x a ^ 2 ∂letterLaw L μ) = heightMoment μ 2 / L ∧
    (∫ a, (delta x a - (pieceHeight a.2 : ℝ) / L) ∂letterLaw L μ) = 0 ∧
    (∫ a, (delta x a - (pieceHeight a.2 : ℝ) / L)^2 ∂letterLaw L μ) =
      (1 - 1 / (L : ℝ)) * (heightMoment μ 2 / L) := by
  let I : ZMod L → ℝ := fun y => if y = x then 1 else 0
  let D : Mark → ℝ := fun g => pieceHeight g
  have raw (a : Letter L) : delta x a = I a.1 * D a.2 := by
    by_cases h : a.1 = x <;> simp [delta, I, D, h]
  have centered (a : Letter L) : delta x a - (pieceHeight a.2 : ℝ) / L =
      (I a.1 - 1 / (L : ℝ)) * D a.2 := by
    rw [raw]
    unfold D
    ring
  rw [letterLaw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [raw]
    rw [integral_prod_mul I D, average x (fun z => z)]
    simp only [heightMoment, pow_one, D]
    ring
  · simp_rw [raw, mul_pow]
    rw [integral_prod_mul (fun y => I y ^ 2) (fun g => D g ^ 2),
      average x (fun z => z ^ 2)]
    unfold heightMoment D
    ring
  · simp_rw [centered]
    rw [integral_prod_mul (fun y => I y - 1 / (L : ℝ)) D,
      average x (fun z => z - 1 / (L : ℝ))]
    ring
  · simp_rw [centered, mul_pow]
    rw [integral_prod_mul (fun y => (I y - 1 / (L : ℝ)) ^ 2) (fun g => D g ^ 2),
      average x (fun z => (z - 1 / (L : ℝ)) ^ 2)]
    unfold heightMoment D
    ring

end TetrominoDeposition.FiniteRing.Width
