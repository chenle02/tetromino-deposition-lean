/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.MeanDuration
public import TetrominoDeposition.Cell.ReadInitial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma follow_launch (h : MarkedClocks α P N B) (u t : ℝ)
    (e : Bool) (i : ℤ) (a : ℝ)
    (hle : ∀ f, f i + a ≤ siteLaunch u (0,e) f 0) :
    let F : Profile ℝ → ℝ := fun f => f 0
    a ≤ readMean P N B u (F ∘ siteLaunch u (0,e)) t - readMean P N B u F t := by
  intro F
  let Y := scoreProfile N B u t
  have hf := site_readout 0
  have hi := fromZero_int (cell_inputs h) .output u i t.toNNReal
  have hj : Integrable (F ∘ siteLaunch u (0,e) ∘ Y) P :=
    (hf.after u (0,e)).test.integrable h u t
  have he : (∫ ω, (scoreFromZero N (marks ∘ B) .output u i t.toNNReal ω + a) ∂P) ≤
      readMean P N B u (F ∘ siteLaunch u (0,e)) t :=
    integral_mono (hi.add (integrable_const a)) hj (fun ω => hle (Y ω))
  rw [integral_add hi (integrable_const a),integral_const,probReal_univ,one_smul,
    (same_score (cell_inputs h) .output u t.toNNReal i).integral_eq] at he
  exact le_sub_iff_add_le'.mpr he

lemma direction_rate (h : MarkedClocks α P N B) (u t : ℝ) :
    1 - (α:ℝ) + (α:ℝ) * u ≤ localGenerator α u {0} (fun G =>
      readMean P N B u G t) (fun f => f 0) := by
  have hs := follow_launch h u t false 0 1 (by intro f; simp [siteLaunch])
  have he := follow_launch h u t true (0+1) u (by
    intro f
    simp [siteLaunch])
  simp only [localGenerator,Finset.sum_product,Finset.sum_singleton,Fintype.sum_bool]
  rw [add_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left he α.property.1) ?_
  change 1 - (α:ℝ) ≤ ((1 - fraction α : Time):ℝ) * _
  rw [NNReal.coe_sub (fraction_le α),NNReal.coe_one]
  exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr α.property.2))

end TetrominoDeposition.Cell
