/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

def intervalMean (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u θ : ℝ) (b T : ℕ) (t : Time) : ℝ :=
  ∫ ω, intervalExp side u θ b T t 0 (sampleScores N B ω) ∂P

lemma intervalMean_nonneg (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u θ : ℝ) (b T : ℕ) (t : Time) :
    0 ≤ intervalMean P N B side u θ b T t :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma interval_integrable (h : Inputs μ P N B) (side : EndFixed) (u θ : ℝ)
    (hb : 0 < b) (T : ℕ) (t : Time) :
    Integrable (intervalExp side u θ b T t 0 ∘ sampleScores N B) P := by
  let f := fun (j : ℕ) ω => Real.exp (θ/T * scoreFromZero N B side u j t ω)
  have hi : Integrable (fun ω => ∑ j ∈ Finset.range b, f j ω) P :=
    integrable_finsetSum _ (fun j _ => score_exp_int h side u j t _)
  refine hi.mono' (shifted_interval h side u θ b T t 0).aemeasurable_snd.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [comp_apply,intervalExp,Real.norm_of_nonneg (Real.exp_pos _).le,interval_zero]
  obtain ⟨j,hj,he⟩ := sitePeak_eq hb fun j => scoreFromZero N B side u j t ω
  rw [blockScore,he,mul_div_right_comm]
  exact Finset.single_le_sum (f:=fun j => f j ω) (fun _ _ => (Real.exp_pos _).le)
    (Finset.mem_range.mpr hj)

end TetrominoDeposition.Cell
