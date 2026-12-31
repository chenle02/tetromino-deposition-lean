/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalStep
public import TetrominoDeposition.Cell.IndependentCover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

variable [IsProbabilityMeasure μ]

lemma interval_step (h : Inputs μ P N B) (hθ : 0 < θ) (hb : 0 < b)
    (hw : Integrable (blockWeight N B side u θ b T) P) (t : Time) :
    intervalMean P N B side u θ b T (t+T) ≤
      (∫ ω, blockWeight N B side u θ b T ω ∂P) * intervalMean P N B side u θ b T t := by
  let R := sampleRecord N B
  let U := fun i => charge side u θ b T i ∘ endRecord side T t ∘ R
  let V := fun i => (intervalExp side u θ b T t i ∘ Prod.snd) ∘ restRecord side T t ∘ R
  let G := fun i => charge side u θ b T i ∘ R
  refine independent_cover (U:=U) (V:=V) (G:=G)
    (interval_integrable h side u θ hb T (t+T))
    (fun _ => (Real.exp_pos _).le) (fun _ _ => charge_nonneg _ _ _ _ _ _ _)
    (fun _ _ => (Real.exp_pos _).le) (charge_law h side u θ b T t)
    (rest_law h side u θ b T t) ?_ hw (interval_integrable h side u θ hb T t)
    (fun _ => (Real.exp_pos _).le) (fun _ _ => charge_nonneg _ _ _ _ _ _ _) ?_ ?_
  · exact fun i => (end_indep h side T t).comp (charge_meas side u θ b T i)
      ((intervalExp_meas side u θ b T t i).comp measurable_snd)
  · filter_upwards [search_event h.1] with ω hω
    exact charges_le B hω.1 hω.2 side u θ b T
  · filter_upwards [search_event h.1] with ω hω
    exact interval_product hω.1 hω.2 (B ω) side u hθ hb T t

end TetrominoDeposition.Cell
