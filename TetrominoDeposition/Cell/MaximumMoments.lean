/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.BoxExitTarget
public import TetrominoDeposition.Cell.MeanHinge
public import TetrominoDeposition.Cell.ScoreMGF
public import Mathlib.Probability.Moments.IntegrableExpMul

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma full_exp (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * fullPrice y u b t (N ω) (M ω))) P := by
  let X := fun i => scoreFromZero N (marks ∘ M) .output u i t
  have hi := (score_exp_int (cell_inputs h) .output u 0 t θ).add
    ((score_exp_int (cell_inputs h) .output u y t θ).mul_const (Real.exp (θ*b)))
  refine hi.mono' (Real.measurable_exp.comp_aemeasurable
    (aemeasurable_const.mul (full_int h t y u b).aemeasurable)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro ω
  change ‖Real.exp (θ * max (X 0 ω) (X y ω + b))‖ ≤
    Real.exp (θ * X 0 ω) + Real.exp (θ * X y ω) * Real.exp (θ*b)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,← mul_add]
  rcases max_choice (X 0 ω) (X y ω + b) with e|e
  · rw [e]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [e]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma full_moment (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b : ℝ) (k : ℕ) :
    Integrable (fun ω => fullPrice y u b t (N ω) (M ω) ^ k) P :=
  integrable_pow_of_integrable_exp_mul one_ne_zero (full_exp h t y u b 1)
    (full_exp h t y u b (-1)) k

end Competition

end TetrominoDeposition.Cell
