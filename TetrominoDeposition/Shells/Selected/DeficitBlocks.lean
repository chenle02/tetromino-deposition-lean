/-
Le Chen. Compare a product of short score moments with a single long score moment. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Fixed
public import TetrominoDeposition.Cell.BlockDeviation
public import TetrominoDeposition.Cell.OneCellLaw
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval}

lemma flat_blocks (h : MarkedClocks α P N B) (t y : ℝ) (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    mgf (fun ω => flat N B t ω - y) P a ^ m ≤
      mgf (fun ω => flat N B (m*t) ω - m*y) P a := by
  let U := Cell.marks ∘ B
  let F := Cell.batch .output 0 t.toNNReal m 0 ∘ Cell.sampleScores N U
  have hi := Cell.cell_inputs h
  have hp := Cell.block_law hi .output 0 t.toNNReal m 0
  have hx := Cell.fromZero_int hi .output 0 0 t.toNNReal
  have he : mgf (∑ i, Cell.samples F i) P a = mgf (flat N B t) P a ^ m :=
    Cell.sample_mgf hx.aemeasurable hp a
  have hl : (∑ i, Cell.samples F i) ≤ᵐ[P] flat N B (m*t) := by
    unfold flat
    rw [Real.toNNReal_mul (Nat.cast_nonneg _),Real.toNNReal_natCast]
    filter_upwards [Cell.search_event hi.1] with ω hw
    rw [Finset.sum_apply]
    exact Cell.gain_sum hw.1 hw.2 (U ω) t.toNNReal .output 0 m 0
  have hg : mgf (flat N B t) P a ^ m ≤ mgf (flat N B (m*t)) P a := by
    rw [← he]
    exact mgf_mono_of_nonneg hl ha (Cell.score_exp_int hi .output 0 0 _ _)
  simp only [sub_eq_add_neg,mgf_add_const,mul_pow]
  rw [← Real.exp_natCast_mul,show (m:ℝ)*(a * -y) = a * -(m*y) by ring]
  exact mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le

end TetrominoDeposition.Shells.Selected
