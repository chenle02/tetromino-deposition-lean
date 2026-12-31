/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.ScoreConvex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

variable [IsProbabilityMeasure μ]

lemma speed_convex (h : Inputs μ P N B) (side : EndFixed) :
    ConvexOn ℝ Set.univ (lineSpeed P N B side) := by
  refine ⟨convex_univ,?_⟩
  intro u h₁ v h₂ a b ha hb hab
  by_contra! he
  obtain ⟨t,_,ht⟩ := speed_witness he
  have hs := (mean_convex h side 0 t).2 h₁ h₂ ha hb hab
  have hu := mul_le_mul_of_nonneg_left (mean_below_speed h side u 0 t) ha
  have hv := mul_le_mul_of_nonneg_left (mean_below_speed h side v 0 t) hb
  simp only [smul_eq_mul] at hs ht
  linarith

end TetrominoDeposition.Cell
