/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.SecondBlock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

lemma join_exp_integrable (h : MarkedClocks α P N B) (hθ : 0 ≤ θ)
    (u : ℝ) (z : ℤ) (t : Time) (m : ℝ) :
    Integrable (fun ω => Real.exp (θ * (joinedGain N (marks ∘ B) u z t ω - m))) P := by
  have hg := (gain_mean h u z t).1
  have hi := score_exp_int (cell_inputs h) .output u z (t+t) θ
  refine (hi.div_const (Real.exp (θ*m))).mono'
    (Real.measurable_exp.comp_aemeasurable
      (((hg.sub (integrable_const m)).const_mul θ).aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [search_event h.1] with ω hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_sub,Real.exp_le_exp,← mul_sub]
  have hh : 0 ≤ secondScore N (marks ∘ B) u z t ω := lineScore_nonneg hw.1 hw.2
  exact mul_le_mul_of_nonneg_left (by unfold joinedGain; linarith) hθ

lemma field_exp (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hu : |u| ≤ U) (hθ : |θ| ≤ 1/(2*gainBound α U))
    (z j : ℤ) (t : Time) :
    let M := marks ∘ B
    let m := cellMean P N M u z t
    let X := fun ω => Real.exp (θ * (incomingField N M u t ω j - m))
    Integrable X P ∧ (∫ ω, X ω ∂P) ≤ Real.exp (gainBound α U^2 * θ^2 * t) := by
  have he : cellMean P N (marks ∘ B) u z t = cellMean P N (marks ∘ B) u j t := by
    unfold cellMean
    rw [(same_score (cell_inputs h) .output u t z).integral_eq,
      (same_score (cell_inputs h) .output u t j).integral_eq]
  dsimp only
  rw [he]
  exact ((scoreConcentration α ha U ((abs_nonneg _).trans hu) Ω P N B h u hu j t).1 θ hθ).2.2

end TetrominoDeposition.Cell
