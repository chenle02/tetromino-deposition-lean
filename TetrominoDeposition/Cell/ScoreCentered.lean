/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SpatialLogTarget
public import TetrominoDeposition.Cell.MeanHinge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

lemma mad_nonneg (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u : ℝ) :
    0 ≤ scoreMAD P N B T u :=
  integral_nonneg fun _ => abs_nonneg _

lemma spread_nonneg (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u : ℝ) (j : ℕ) :
    0 ≤ siteSpread P N B T u j :=
  integral_nonneg fun _ => abs_nonneg _

lemma centered_site (h : MarkedClocks α P N B) (T : Time) (u : ℝ) (y : ℤ) :
    let X := scoreFromZero N (marks ∘ B) .output u
    let a := ∫ ω, X 0 T ω ∂P
    (∫ ω, |X y T ω - a| ∂P) = scoreMAD P N B T u := by
  intro X a
  exact ((same_score (cell_inputs h) .output u T y).comp
    (show Measurable (fun x : ℝ => |x-a|) by fun_prop)).integral_eq

lemma spread_upper (h : MarkedClocks α P N B) (T : Time) (u : ℝ) (j : ℕ) :
    siteSpread P N B T u j ≤ 2 * scoreMAD P N B T u := by
  let X := scoreFromZero N (marks ∘ B) .output u
  let a := ∫ ω, X 0 T ω ∂P
  have hi (y : ℤ) : Integrable (fun ω => |X y T ω - a|) P :=
    ((score_int h T y u).sub (integrable_const a)).abs
  calc
    _ ≤ ∫ ω, |X 0 T ω - a| + |X j T ω - a| ∂P := by
      refine integral_mono (diff_mean h T j u).1.abs ((hi 0).add (hi j)) fun ω => ?_
      change |X 0 T ω - X j T ω| ≤ |X 0 T ω - a| + |X j T ω - a|
      rw [abs_sub_comm (X j T ω)]
      exact abs_sub_le _ _ _
    _ = _ := by rw [integral_add (hi 0) (hi j),centered_site h,centered_site h,two_mul]

end Competition

end TetrominoDeposition.Cell
