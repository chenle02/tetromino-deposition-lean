/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.CutRecordLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

lemma shifted_interval (h : Inputs μ P N B) (side : EndFixed) (u θ : ℝ)
    (b T : ℕ) (t : Time) (i : ℤ) :
    IdentDistrib (intervalExp side u θ b T t i ∘ sampleScores N B)
      (intervalExp side u θ b T t 0 ∘ sampleScores N B) P P := by
  have he := (score_field_law h (i*b)).comp (intervalExp_meas side u θ b T t 0)
  simpa only [intervalExp,intervalMax,comp_def,column,shift,zero_mul,add_zero,sampleScores]
    using he

variable [IsProbabilityMeasure μ]

lemma rest_law (h : Inputs μ P N B) (side : EndFixed) (u θ : ℝ)
    (b T : ℕ) (t : Time) (i : ℤ) :
    IdentDistrib ((intervalExp side u θ b T t i ∘ Prod.snd) ∘
      restRecord side T t ∘ sampleRecord N B)
      (intervalExp side u θ b T t 0 ∘ sampleScores N B) P P := by
  refine IdentDistrib.trans ?_ (shifted_interval h side u θ b T t i)
  cases side
  · have eq : (intervalExp .output u θ b T t i ∘ Prod.snd) ∘
        restRecord .output T t ∘ sampleRecord N B =
        intervalExp .output u θ b T t i ∘ sampleScores N B :=
      funext fun ω => past_max (sampleRecord N B ω) .output u θ b T t i
    rw [eq]
    exact IdentDistrib.refl (shifted_interval h .output u θ b T t i).aemeasurable_fst
  · exact (split_records h T).2.comp
      ((intervalExp_meas .input u θ b T t i).comp measurable_snd)

end TetrominoDeposition.Cell
