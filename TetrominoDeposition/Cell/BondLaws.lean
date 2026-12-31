/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.AgeDifference

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

omit [IsProbabilityMeasure μ] in
lemma bond_int (h : Inputs μ P N M) (w : Window) (u : ℝ) (z : ℤ) :
    Integrable (fun ω => bond (sampleScores N M ω) w u z) P :=
  (((lineScore_mean h (z+1) w .output u).1).sub
    (lineScore_mean h z w .output u).1).add (integrable_const u)

omit [IsProbabilityMeasure μ] in
lemma bond_mean (h : Inputs μ P N M) (t : Time) (u : ℝ) (z : ℤ) :
    (∫ ω, bond (sampleScores N M ω) (initialWindow t) u z ∂P) = u := by
  let F i := scoreFromZero N M .output u i t
  have hi (i) : Integrable (F i) P := (lineScore_mean h i _ _ _).1
  change (∫ ω, F (z+1) ω - F z ω + u ∂P) = u
  have ih : Integrable (fun ω => F (z+1) ω - F z ω) P := (hi _).sub (hi _)
  rw [integral_add ih (integrable_const _),integral_sub (hi _) (hi _),
    integral_const,probReal_univ,one_smul]
  unfold F
  rw [(same_score h .output u t (z+1)).integral_eq,(same_score h .output u t z).integral_eq]
  ring

def sigma (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (s : Time) :=
  ∫ ω, oldEdges s (sampleScores N M ω) 0 ∂P

omit [IsProbabilityMeasure μ] in
lemma old_mean (h : Inputs μ P N M) (s : Time) (z : ℤ) :
    (∫ ω, oldEdges s (sampleScores N M ω) z ∂P) = sigma P N M s := by
  have hl := (score_field_law h z).comp ((measurable_pi_apply 0).comp (old_meas s))
  simpa only [sigma,comp_def,oldEdges,bond,shift,zero_add,add_comm (1:ℤ) z,sampleScores]
    using hl.integral_eq

omit [IsProbabilityMeasure μ] in
lemma changed_mean (h : Inputs μ P N M) (s t : Time) (z : ℤ) :
    (∫ ω, changedEdges s t (sampleScores N M ω) z ∂P) =
    ∫ ω, changedEdges s t (sampleScores N M ω) 0 ∂P := by
  have hl := (score_field_law h z).comp ((measurable_pi_apply 0).comp (changed_meas s t))
  simpa only [comp_def,changedEdges,bond,shift,zero_add,add_comm (1:ℤ) z,sampleScores]
    using hl.integral_eq

end TetrominoDeposition.Cell
