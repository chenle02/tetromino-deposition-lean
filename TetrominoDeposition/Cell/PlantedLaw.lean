module

public import TetrominoDeposition.Cell.Plant
public import TetrominoDeposition.Cell.ObservationTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ClockField}

def extraMean (P : Measure Ω) (X : Ω → ClockField) (D : Set ClockField) (p : Tag)
    (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, test D (insertAt p u.toNNReal (X ω)) ∂P

lemma planted_Iic [IsFiniteMeasure P] (mx : Measurable X) (p : Tag) (T r t : Time)
    {D : Set ClockField} (hm : MeasurableSet D) :
    planted P X p T r (D ×ˢ Iic t) = (r:ℝ≥0∞) *
      ∫⁻ u in Ioc (0:ℝ) (min t T : Time), extraMean P X D p u := by
  let F : ClockField × Time → ℝ≥0∞ := (D ×ˢ Iic t).indicator 1
  have hF : Measurable F := measurable_const.indicator (hm.prod measurableSet_Iic)
  have he (u : ℝ) :
      (∫⁻ ω, F (insertAt p u.toNNReal (X ω),u.toNNReal) ∂P) =
      (Iic (t:ℝ)).indicator (extraMean P X D p) u := by
    by_cases hu : u ≤ (t:ℝ)
    · rw [Set.indicator_of_mem (show u ∈ Iic (t:ℝ) from hu)]
      apply lintegral_congr
      intro ω
      by_cases hd : insertAt p u.toNNReal (X ω) ∈ D <;>
        simp [F, test, Real.toNNReal_le_iff_le_coe, hu, hd]
    · simp [F,Set.indicator,Real.toNNReal_le_iff_le_coe,hu]
  rw [← lintegral_indicator_one (hm.prod measurableSet_Iic),
    planted_integral (F := (D ×ˢ Iic t).indicator 1) mx p T r hF]
  unfold F at he
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, NNReal.coe_min, min_comm]

end TetrominoDeposition.Cell
