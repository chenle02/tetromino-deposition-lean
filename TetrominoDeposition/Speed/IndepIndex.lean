/-
Le Chen. Integrating F(D(ω), P) over ν ⊗ μ when the index D depends on the
clocks only: the lower integral is Σ_m μ{D = m} ∫⁻ F(m,·) dν. With
∫⁻ F(m,·) ≤ ε m + C this gives ε E D + C. Used for the search radius in I7.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Speed

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {ν : Measure α} {μ : Measure β} [SFinite ν] [SFinite μ]

lemma indicator_sum (D : β → ℕ) (F : ℕ → α → ℝ≥0∞) (z : α × β) :
    F (D z.2) z.1 = ∑' m, ({ω | D ω = m}.indicator 1 z.2) * F m z.1 := by
  rw [tsum_eq_single (D z.2)]
  · simp
  · intro m hm
    simp [Set.indicator_of_notMem (show z.2 ∉ {ω | D ω = m} from fun h => hm h.symm)]

theorem lintegral_indep_index {D : β → ℕ} (hD : Measurable D) {F : ℕ → α → ℝ≥0∞}
    (hF : ∀ m, AEMeasurable (F m) ν) :
    ∫⁻ z, F (D z.2) z.1 ∂(ν.prod μ) = ∑' m, μ {ω | D ω = m} * ∫⁻ P, F m P ∂ν := by
  have hs (m : ℕ) : MeasurableSet {ω | D ω = m} := hD (measurableSet_singleton m)
  simp_rw [indicator_sum D F]
  rw [lintegral_tsum (f := fun m (z : α × β) => {ω | D ω = m}.indicator 1 z.2 * F m z.1)
    fun m => by
      have h1 : Measurable fun z : α × β => {ω | D ω = m}.indicator (1 : β → ℝ≥0∞) z.2 :=
        (measurable_one.indicator (hs m)).comp measurable_snd
      exact h1.aemeasurable.mul (hF m).comp_fst]
  congr 1
  funext m
  have := lintegral_prod_mul (μ := ν) (ν := μ) (f := F m)
    (g := {ω | D ω = m}.indicator 1) (hF m)
    (measurable_one.indicator (hs m)).aemeasurable
  rw [show (fun z : α × β => {ω | D ω = m}.indicator 1 z.2 * F m z.1) =
    fun z => F m z.1 * {ω | D ω = m}.indicator 1 z.2 from funext fun z => mul_comm _ _, this,
    lintegral_indicator_one (hs m), mul_comm]

/-- With ∫⁻ F(m,·) ≤ ε m + C for every m, the integral is at most ε E D + C. -/
theorem lintegral_indep_index_le [IsProbabilityMeasure μ] {D : β → ℕ} (hD : Measurable D)
    {F : ℕ → α → ℝ≥0∞} (hF : ∀ m, AEMeasurable (F m) ν) {ε C : ℝ≥0∞}
    (hb : ∀ m, ∫⁻ P, F m P ∂ν ≤ ε * m + C) :
    ∫⁻ z, F (D z.2) z.1 ∂(ν.prod μ) ≤ ε * ∫⁻ ω, (D ω : ℝ≥0∞) ∂μ + C := by
  rw [lintegral_indep_index hD hF]
  have hs (m : ℕ) : MeasurableSet {ω | D ω = m} := hD (measurableSet_singleton m)
  calc ∑' m, μ {ω | D ω = m} * ∫⁻ P, F m P ∂ν
      ≤ ∑' m, μ {ω | D ω = m} * (ε * m + C) :=
        tsum_le_tsum fun m => mul_le_mul_of_nonneg_left (hb m) bot_le
    _ = ε * ∑' m, μ {ω | D ω = m} * m + C * ∑' m, μ {ω | D ω = m} := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
        congr 1; funext m; ring
    _ = ε * ∫⁻ ω, (D ω : ℝ≥0∞) ∂μ + C := by
        have h1 : ∑' m, μ {ω | D ω = m} = 1 := by
          rw [← measure_iUnion (fun i j hij => Set.disjoint_left.2
            fun x (hi : D x = i) (hj : D x = j) => hij (hi.symm.trans hj)) hs]
          rw [show (⋃ m, {ω | D ω = m}) = Set.univ from
            Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨D ω, rfl⟩, measure_univ]
        have h2 : ∫⁻ ω, (D ω : ℝ≥0∞) ∂μ = ∑' m, μ {ω | D ω = m} * m := by
          have := lintegral_indep_index (ν := (Measure.dirac (0:ℕ))) (μ := μ) hD
            (F := fun m _ => (m : ℝ≥0∞)) fun m => aemeasurable_const
          simp only [lintegral_const, measure_univ, mul_one] at this
          rw [← this]
          rw [lintegral_prod _ (by fun_prop)]
          simp
        rw [h1, h2, mul_one]

end TetrominoDeposition.Speed
