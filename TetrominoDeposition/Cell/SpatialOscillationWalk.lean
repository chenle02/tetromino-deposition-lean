/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationUniform
public import TetrominoDeposition.Gaussian.WalkBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

def walkMoment (D : ℝ≥0) (p : ℕ) : ℝ := ∫ z : ℝ, |z|^p ∂gaussianReal 0 D

lemma walk_moments {ν : Law} [IsProbabilityMeasure ν] {D : ℝ≥0} (hw : Walk ν D) :
    SpatialMoments ν id (walkMoment D) := by
  intro p _ y m _
  obtain ⟨hi,hb⟩ := walk_segment_moment hw
    (show y ≤ y + (m:ℤ) by omega) (d := m) le_rfl p
  unfold Moment
  simp only [id_eq, Real.rpow_natCast]
  refine ⟨by fun_prop,hi,?_⟩
  rw [mul_comm]
  exact hb

lemma walk_osc (D : ℝ≥0) (q : ℝ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, Moment ν (oscillation n y) q C (Real.sqrt n)) ∧
      Oscillation ν := by
  obtain ⟨C,hC,hb⟩ := uniform.{0} (walkMoment D) q hq
  refine ⟨C,hC,?_⟩
  intro ν _ hw
  exact ⟨hb _ ν id (walk_moments hw), from_moments _ ν (walk_moments hw)⟩

end SpatialOscillation

end TetrominoDeposition.Cell
