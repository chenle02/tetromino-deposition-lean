/-
Le Chen. The input test. The failure of a change is at most its density bound times the
failure for the old clocks. The inputs for which all sampled changes succeed with conditional
probability at least 1/2 are found by Markov's inequality. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Choice

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

variable {Z U ι : Type*} [MeasurableSpace Z] [MeasurableSpace U]
  {Θ : Measure Z} {ρ : Measure U}

/-- One change with density at most K. -/
theorem changed_failure {F : Z × U → Z} (hF : Measurable F) {K : ℝ≥0∞}
    (hd : (Θ.prod ρ).map F ≤ K • Θ) {B : Set Z} (hB : MeasurableSet B) :
    (Θ.prod ρ) (F ⁻¹' B) ≤ K*Θ B := by
  rw [← Measure.map_apply hF hB]
  exact hd B

/-- All changes of a finite family. -/
theorem all_failures [Fintype ι] {F : ι → Z × U → Z} (hF : ∀ i, Measurable (F i))
    {K p : ι → ℝ≥0∞} (hd : ∀ i, (Θ.prod ρ).map (F i) ≤ K i • Θ) {B : ι → Set Z}
    (hB : ∀ i, MeasurableSet (B i)) (hp : ∀ i, Θ (B i) ≤ p i) :
    (Θ.prod ρ) (⋃ i, F i ⁻¹' B i) ≤ ∑ i, K i*p i :=
  (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (changed_failure (hF i) (hd i) (hB i)).trans (mul_le_mul_right (hp i) _))

/-- The inputs whose conditional failure is less than 1/2. -/
def passing (ρ : Measure U) (T : Set (Z × U)) : Set Z := {z | ρ (Prod.mk z ⁻¹' T) < 2⁻¹}

theorem passing_meas [SFinite ρ] {T : Set (Z × U)} (hT : MeasurableSet T) :
    MeasurableSet (passing ρ T) :=
  measurableSet_lt (measurable_measure_prodMk_left hT) measurable_const

omit [MeasurableSpace Z] in
theorem passing_congr {T : Set (Z × U)} {z z' : Z} (h : ∀ u, (z,u) ∈ T ↔ (z',u) ∈ T) :
    z ∈ passing ρ T ↔ z' ∈ passing ρ T := by
  have : Prod.mk z ⁻¹' T = Prod.mk z' ⁻¹' T := Set.ext h
  simp only [passing,mem_ofPred_eq,this]

/-- Markov's inequality for the conditional failure. -/
theorem passing_large [SFinite Θ] [SFinite ρ] {T : Set (Z × U)} (hT : MeasurableSet T) :
    Θ (passing ρ T)ᶜ ≤ 2*(Θ.prod ρ) T := by
  have h := mul_meas_ge_le_lintegral (μ := Θ) (measurable_measure_prodMk_left (ν := ρ) hT) 2⁻¹
  rw [← Measure.prod_apply hT] at h
  have he : (passing ρ T)ᶜ = {z | 2⁻¹ ≤ ρ (Prod.mk z ⁻¹' T)} := by
    ext z; simp [passing]
  rw [he]
  calc Θ {z | 2⁻¹ ≤ ρ (Prod.mk z ⁻¹' T)}
      = 2*(2⁻¹*Θ {z | 2⁻¹ ≤ ρ (Prod.mk z ⁻¹' T)}) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]
    _ ≤ _ := mul_le_mul_right h _

theorem passing_real [IsProbabilityMeasure Θ] [IsProbabilityMeasure ρ] {T : Set (Z × U)}
    (hT : MeasurableSet T) {ξ : ℝ} (hp : (Θ.prod ρ).real T ≤ ξ/2) :
    1-ξ ≤ Θ.real (passing ρ T) := by
  have h := ENNReal.toReal_mono (by finiteness) (passing_large (Θ := Θ) (ρ := ρ) hT)
  rw [ENNReal.toReal_mul] at h
  change Θ.real (passing ρ T)ᶜ ≤ 2*(Θ.prod ρ).real T at h
  rw [probReal_compl_eq_one_sub (passing_meas hT)] at h
  linarith

theorem passing_success [IsProbabilityMeasure ρ] {T : Set (Z × U)} (hT : MeasurableSet T)
    {z : Z} (hz : z ∈ passing ρ T) : 2⁻¹ ≤ ρ {u | (z,u) ∉ T} := by
  have hm : MeasurableSet (Prod.mk z ⁻¹' T) := measurable_prodMk_left hT
  change 2⁻¹ ≤ ρ (Prod.mk z ⁻¹' T)ᶜ
  rw [prob_compl_eq_one_sub hm]
  refine ENNReal.le_sub_of_add_le_left (by finiteness) ?_
  calc ρ (Prod.mk z ⁻¹' T)+2⁻¹ ≤ 2⁻¹+2⁻¹ := add_le_add_left hz.le _
    _ = 1 := ENNReal.inv_two_add_inv_two

end TetrominoDeposition.Shells.Lines
