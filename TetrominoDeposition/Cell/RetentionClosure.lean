/-
Le Chen. Integrate a finite stopped trial comparison over an independent field. For Chapter
13.
-/
module

public import TetrominoDeposition.Cell.RetentionCompare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Retention

variable {δ : unitInterval} {f g : TrialField → ℝ} {J : List Slot}

lemma resample_le {c : ℝ} (hf : Integrable f (fieldLaw δ)) (hg : Integrable g (fieldLaw δ))
    (h : ∀ x, resample δ J f x ≤ c * resample δ J g x) :
    (∫ x, f x ∂fieldLaw δ) ≤ c * (∫ x, g x ∂fieldLaw δ) := by
  obtain ⟨hf',ef⟩ := resample_integral δ J hf
  obtain ⟨hg',eg⟩ := resample_integral δ J hg
  rw [←ef,←eg,←integral_const_mul]
  exact integral_mono hf' (hg'.const_mul c) h

theorem fieldBounds : FieldBounds := by
  intro δ J P
  refine ⟨inferInstance,fun _ hf => resample_integral δ J hf,?_⟩
  intro Y Z C S hy hz hc hs h
  exact ⟨resample_le (J:=J) hz hy fun x => (comparison_at h x).1,
    resample_le (J:=J) hs hc fun x => (comparison_at h x).2⟩

/-- The comparison on fields is conditional on the indicated finite
representation and integrability. -/
theorem retentionComparison : RetentionComparison :=
  ⟨stoppedTrials,fieldBounds⟩

end TetrominoDeposition.Cell.Retention
