/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.ExpectedDepth
public import TetrominoDeposition.Cell.TiltDepth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

lemma lineScore_mean (h : Inputs μ P N B) (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ) :
    let M := fun ω => lineScore (N ω) (B ω) z w side u
    Integrable M P ∧ 0 ≤ (∫ ω, M ω ∂P) ∧
      (∫ ω, M ω ∂P) ≤ 96 * Real.exp 1 * (1 + |u|) * ((w.val.2 : ℝ) - w.val.1) := by
  refine depth_domination h.1 z w side (add_nonneg zero_le_one (abs_nonneg _))
    (lineScore_ae h z w side u) ?_
  filter_upwards [search_event h.1] with ω hw
  exact ⟨lineScore_nonneg hw.1 hw.2,score_bound hw.1 hw.2⟩

lemma lineScore_difference (h : Inputs μ P N B) (z : ℤ) (w : Window)
    (side : EndFixed) (u v : ℝ) :
    (∫ ω, |lineScore (N ω) (B ω) z w side u - lineScore (N ω) (B ω) z w side v| ∂P) ≤
      96 * Real.exp 1 * |u-v| * ((w.val.2 : ℝ) - w.val.1) := by
  have hm := lineScore_ae h z w side
  refine (depth_domination h.1 z w side (abs_nonneg (u-v))
    ((continuous_abs : Continuous (fun x : ℝ => |x|)).measurable.comp_aemeasurable
      ((hm u).sub (hm v))) ?_).2.2
  filter_upwards [search_event h.1] with ω hw
  refine ⟨abs_nonneg _,?_⟩
  rw [mul_right_comm]
  exact (score_pointwise hw.1 hw.2 (B ω) z w side u).2.2.2.2 v

end TetrominoDeposition.Cell
