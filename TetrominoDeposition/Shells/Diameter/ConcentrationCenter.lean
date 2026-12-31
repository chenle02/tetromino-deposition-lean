/-
Le Chen. Centered indicators of local clock tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Regions
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

def centered (μ : Measure AxisZ) (E : Set AxisZ) (X : AxisZ) : ℝ :=
  E.indicator (fun _ => (1:ℝ)) X - μ.real E

lemma measurable_centered (μ : Measure AxisZ) {E : Set AxisZ} (hE : MeasurableSet E) :
    Measurable (centered μ E) :=
  (measurable_const.indicator hE).sub measurable_const

lemma abs_centered_le (μ : Measure AxisZ) [IsProbabilityMeasure μ] (E : Set AxisZ)
    (X : AxisZ) : |centered μ E X| ≤ 1 := by
  have hl : 0 ≤ μ.real E := measureReal_nonneg
  have hu : μ.real E ≤ 1 := measureReal_le_one
  unfold centered
  rw [abs_le]
  by_cases hx : X ∈ E
  · rw [indicator_of_mem hx]
    constructor <;> linarith only [hl,hu]
  rw [indicator_of_notMem hx]
  constructor <;> linarith only [hl,hu]

lemma local_centered (μ : Measure AxisZ) {E : Set AxisZ} {D : Region}
    (hl : D.Local (fun X => X ∈ E)) : D.Local (centered μ E) := by
  intro X Y hX hY h
  have he : X ∈ E ↔ Y ∈ E := iff_of_eq (hl X Y hX hY h)
  by_cases hx : X ∈ E
  · rw [centered,centered,indicator_of_mem hx,indicator_of_mem (he.mp hx)]
  rw [centered,centered,indicator_of_notMem hx,indicator_of_notMem (mt he.mpr hx)]

lemma integral_centered (μ : Measure AxisZ) [IsProbabilityMeasure μ] {E : Set AxisZ}
    (hE : MeasurableSet E) : (∫ X, centered μ E X ∂μ) = 0 := by
  unfold centered
  rw [integral_sub ((integrable_const _).indicator hE) (integrable_const _),
    integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one,
    integral_const,probReal_univ,one_smul,sub_self]

lemma subgaussian_centered (μ : Measure AxisZ) [IsProbabilityMeasure μ] {E : Set AxisZ}
    (hE : MeasurableSet E) : HasSubgaussianMGF (centered μ E) 1 μ := by
  have hb : ∀ᵐ X ∂μ, centered μ E X ∈ Icc (-1) 1 :=
    Eventually.of_forall fun X => abs_le.mp (abs_centered_le μ E X)
  have he : (‖(1:ℝ) - -1‖₊ / 2)^2 = 1 := by
    apply NNReal.eq
    norm_num [Real.norm_eq_abs]
  rw [← he]
  exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_centered μ hE).aemeasurable hb (integral_centered μ hE)

end TetrominoDeposition.Shells.Diameter
