module

public import TetrominoDeposition.Cell.InsertBin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ClockField}

def plant (X : Ω → ClockField) (p : Tag) (z : ℝ × Ω) :=
  (insertAt p z.1.toNNReal (X z.2),z.1.toNNReal)

lemma plant_meas (mx : Measurable X) (p : Tag) : Measurable (plant X p) := by
  have h : Measurable (fun z : ℝ × Ω => z.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst
  exact ((insert_meas p).comp (h.prodMk (mx.comp measurable_snd))).prodMk h

/-- A time with intensity r du on (0,T], independently of the old
sample. The field in the resulting pair includes this new point. -/
def planted (P : Measure Ω) (X : Ω → ClockField) (p : Tag) (T r : Time) :=
  (r : ℝ≥0∞) • (((volume.restrict (Ioc (0:ℝ) (T:ℝ))).prod P).map (plant X p))

instance planted_finite [IsFiniteMeasure P] (p : Tag) (T r : Time) :
    IsFiniteMeasure (planted P X p T r) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) (T:ℝ))) :=
    ⟨by simp [Real.volume_Ioc]⟩
  constructor
  rw [planted, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

lemma planted_integral [IsFiniteMeasure P] (mx : Measurable X) (p : Tag) (T r : Time)
    {F : ClockField × Time → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂planted P X p T r) = (r : ℝ≥0∞) *
      ∫⁻ u in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, F (insertAt p u.toNNReal (X ω),u.toNNReal) ∂P := by
  rw [planted, lintegral_smul_measure,lintegral_map hF (plant_meas mx p)]
  exact congrArg (fun z : ℝ≥0∞ => (r:ℝ≥0∞) * z)
    (lintegral_prod (F ∘ plant X p) (hF.comp (plant_meas mx p)).aemeasurable)

end TetrominoDeposition.Cell
