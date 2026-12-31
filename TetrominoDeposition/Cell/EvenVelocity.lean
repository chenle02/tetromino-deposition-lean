/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {side : EndFixed} {u v : ℝ} {z : ℤ} {t : Time}

lemma opposite_tilt_law (h : MarkedClocks α P N B) (side : EndFixed) (u : ℝ) (t : Time) :
    IdentDistrib (scoreFromZero N (marks ∘ B) side (-u) 0 t)
      (scoreFromZero N (marks ∘ B) side u 0 t) P P := by
  have he := (one_cell_field h).comp (observe_meas side u t 0).fst
  unfold scoreFromZero
  simpa only [comp_def,observe,scores,fun ω =>
    (cell_reflection (N ω) (B ω) (initialWindow t)).2 0 side u,neg_zero] using he

lemma cell_even (h : MarkedClocks α P N B) (u : ℝ) :
    velocity P N (marks ∘ B) (-u) = velocity P N (marks ∘ B) u := by
  unfold velocity lineSpeed
  simp only [fun t => (opposite_tilt_law h .output u t).integral_eq]

lemma cell_convex (h : MarkedClocks α P N B) :
    ConvexOn ℝ Set.univ (velocity P N (marks ∘ B)) :=
  speed_convex (cell_inputs h) .output

lemma minimum_zero (h : MarkedClocks α P N B) (u : ℝ) :
    velocity P N (marks ∘ B) 0 ≤ velocity P N (marks ∘ B) u := by
  have he := (cell_convex h).2 (mem_univ (-u)) (mem_univ u)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,mul_neg,neg_add_cancel,cell_even h] at he
  linarith

end TetrominoDeposition.Cell
