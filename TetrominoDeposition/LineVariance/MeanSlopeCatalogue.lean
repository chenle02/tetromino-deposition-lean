/-
Le Chen. T:line-variance. The four row bounds and exponential costs. Book, Chapters 8 and
12.
-/
module

public import TetrominoDeposition.LineVariance.MeanSlopeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

namespace MeanSlope

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma rows_and_readers : ∀ g : Mark,
    let w := Landing.width g
    1 ≤ w ∧ w ≤ 4 ∧ (footprint g).card = w ∧ (readers g).card ≤ w + 2 ∧
    ∀ j ∈ footprint g, 1 + (rows g j).sup id ≤ 5 - w := by
  decide

/-- A Taylor bound through degree five suffices, also at width two
where the bound is closest to 15/2. -/
private lemma width_cost {w : ℕ} (hw : 1 ≤ w) (hw' : w ≤ 4) :
    ((w : ℝ) + 2) * Real.exp ((5 - (w : ℝ)) / 4) - 1 ≤ 15 / 2 := by
  have h : (w : ℝ) ≤ 4 := by exact_mod_cast hw'
  have h' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have he := Real.exp_bound' (x := (5 - (w : ℝ)) / 4) (by linarith)
    (by linarith) (n := 6) (by decide)
  refine (sub_le_sub (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (w : ℝ) + 2))
    (le_refl (1 : ℝ))).trans ?_
  interval_cases w <;> norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma vertical_data : ∀ g : Mark, ¬ Cell.interacting g →
    Landing.width g = 1 ∧ (piece g.1).card ≤ 4 ∧
    ∀ j ∈ footprint g, readers g = {j} ∧ weight g j j = ((piece g.1).card : ℤ) := by
  unfold Cell.interacting
  decide

lemma mass_bounds (μ : Measure Mark) [IsProbabilityMeasure μ] :
    0 ≤ interactionMass μ ∧ interactionMass μ ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma mass_le_width (μ : Measure Mark) [IsProbabilityMeasure μ] :
    interactionMass μ ≤ interactionWidth μ := by
  let A := {g : Mark | Cell.interacting g}
  have ha : MeasurableSet A := (Set.to_countable _).measurableSet
  have he : (∫ g, A.indicator (fun _ => (1 : ℝ)) g ∂μ) = interactionMass μ := by
    rw [integral_indicator_const _ ha, smul_eq_mul, mul_one]
    rfl
  rw [← he]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun g => ?_
  by_cases hg : Cell.interacting g
  · rw [indicator_of_mem (show g ∈ A from hg), ite_eq_left hg]
    exact_mod_cast (rows_and_readers g).1
  · rw [indicator_of_notMem (show g ∉ A from hg), ite_eq_right hg]

lemma tilt_bounds {μ : Measure Mark} [IsProbabilityMeasure μ] {θ : ℝ}
    (hθ : |θ| = Real.sqrt (interactionMass μ) / 4) :
    |θ| ≤ 1 / 4 ∧ (4 * |θ|) ^ 2 = interactionMass μ := by
  rw [hθ, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.sq_sqrt (mass_bounds μ).1]
  exact ⟨div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr (mass_bounds μ).2) (by norm_num), rfl⟩

/-- Vertical additions contribute the linear term even for a negative tilt. -/
lemma vertical_exp {μ : Measure Mark} [IsProbabilityMeasure μ] {θ : ℝ}
    (hθ : |θ| = Real.sqrt (interactionMass μ) / 4) {J : ℝ} (h0 : 0 ≤ J) (h4 : J ≤ 4) :
    Real.exp (θ * J) ≤ 1 + (θ * J + interactionMass μ) := by
  obtain ⟨ha, he⟩ := tilt_bounds hθ
  have hj : |θ * J| ≤ 4 * |θ| := by
    rw [abs_mul, abs_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hj 2
  rw [sq_abs, he] at hsq
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hj.trans (by linarith)))).2
  linarith

end MeanSlope

theorem catalogueCost : CatalogueCost := by
  intro g
  obtain ⟨h1, h4, hf, hr, ht⟩ := MeanSlope.rows_and_readers g
  exact ⟨h1, h4, hf, hr, ht, MeanSlope.width_cost h1 h4⟩

end TetrominoDeposition.LineVariance
