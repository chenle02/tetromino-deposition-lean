/-
Le Chen. Integrate a finite stopped trial comparison over an independent field. For Chapter
13.
-/
module

public import TetrominoDeposition.Cell.AverageTrial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Retention

variable {δ : unitInterval} {f g : TrialField → ℝ} {J : List Slot}

theorem resample_integral (δ : unitInterval) (J : List Slot)
    (hf : Integrable f (fieldLaw δ)) :
    Integrable (resample δ J f) (fieldLaw δ) ∧
    (∫ x, resample δ J f x ∂fieldLaw δ) = ∫ x, f x ∂fieldLaw δ := by
  induction J with
  | nil => exact ⟨hf,rfl⟩
  | cons i J ih =>
    have h := refresh_law δ i
    have hm := h.integrable_comp_of_integrable ih.1
    rw [resample_cons]
    refine ⟨hm.integral_prod_left,?_⟩
    have he : AEStronglyMeasurable (resample δ J f)
        (((fieldLaw δ).prod (fieldLaw δ)).map (freshSlot i)) := by
      rw [h.map_eq]
      exact ih.1.aestronglyMeasurable
    refine (integral_prod _ hm).symm.trans ?_
    refine (integral_map h.measurable.aemeasurable he).symm.trans ?_
    rw [h.map_eq,ih.2]

end TetrominoDeposition.Cell.Retention
