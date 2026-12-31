/-
Le Chen. An exponential moment from an exponential tail, at half the rate.
Used for H12a. No model input.
-/
module

public import TetrominoDeposition.Shells.SelectedInputs.FixedTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells.SelectedInputs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `P{z < Y} ≤ C e^{-cz}` for z ≥ 1, then `exp((c/2) Y)` is integrable
with an explicit bound: sum over the integer levels of Y. -/
theorem exp_of_tail {Y : Ω → ℝ} (hY : AEMeasurable Y P) {C c : ℝ} (hc : 0 < c)
    (htail : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < Y ω} ≤ C * Real.exp (-(c*z))) :
    Integrable (fun ω => Real.exp (c/2 * Y ω)) P ∧
      ∫ ω, Real.exp (c/2 * Y ω) ∂P ≤
        max C 1 * Real.exp (c/2) / (1 - Real.exp (-(c/2))) := by
  have hτ : 0 < c/2 := half_pos hc
  have hr0 : 0 ≤ Real.exp (-(c/2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(c/2)) < 1 := (Real.exp_lt_exp.mpr (by linarith : -(c/2) < 0)).trans_eq Real.exp_zero
  have ha : 0 ≤ max C 1 * Real.exp (c/2) :=
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.exp_pos _).le
  let A : ℕ → Set Ω := fun k => if k = 0 then Set.univ else {ω | (k:ℝ) < Y ω}
  have hA : ∀ k, NullMeasurableSet (A k) P := by
    intro k
    by_cases h : k = 0
    · simp only [A, h, ite_true]; exact nullMeasurableSet_univ
    · simp only [A, h, ite_false]; exact nullMeasurableSet_lt aemeasurable_const hY
  let g : ℕ → Ω → ENNReal := fun k =>
    (A k).indicator fun _ => ENNReal.ofReal (Real.exp (c/2 * ((k:ℝ)+1)))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (c/2 * Y ω)) ≤ ∑' k, g k ω := by
    intro ω
    obtain ⟨k, hk, hle⟩ : ∃ k : ℕ, ω ∈ A k ∧ Y ω ≤ (k:ℝ) + 1 := by
      by_cases h : Y ω ≤ 1
      · exact ⟨0, by simp [A], by simpa using h⟩
      · have h' : (1:ℝ) < Y ω := lt_of_not_ge h
        have h1 : 1 < ⌈Y ω⌉₊ := Nat.lt_ceil.mpr (by simpa using h')
        refine ⟨⌈Y ω⌉₊ - 1, ?_, ?_⟩
        · have hne : ⌈Y ω⌉₊ - 1 ≠ 0 := by omega
          simp only [A, hne, ite_false]
          have hlt : ⌈Y ω⌉₊ - 1 < ⌈Y ω⌉₊ := by omega
          show ((⌈Y ω⌉₊ - 1 : ℕ) : ℝ) < Y ω
          exact Nat.lt_ceil.mp hlt
        · have e : ((⌈Y ω⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈Y ω⌉₊ : ℝ) := by
            have : (⌈Y ω⌉₊ - 1) + 1 = ⌈Y ω⌉₊ := by omega
            exact_mod_cast this
          rw [e]
          exact Nat.le_ceil _
    refine le_trans ?_ (le_tsum (fun k => g k ω) k)
    simp only [g, Set.indicator_of_mem hk]
    exact ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hτ.le))
  have hmeas : ∀ k, P (A k) ≤ ENNReal.ofReal (max C 1 * Real.exp (-(c*k))) := by
    intro k
    by_cases h : k = 0
    · subst h
      simp only [A, ite_true, measure_univ, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero,
        mul_one]
      exact ENNReal.one_le_ofReal.mpr (le_max_right _ _)
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      simp only [A, h, ite_false]
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal ((htail k hk1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hterm : ∀ k : ℕ, ∫⁻ ω, g k ω ∂P ≤
      ENNReal.ofReal (max C 1 * Real.exp (c/2) * Real.exp (-(c/2)) ^ k) := by
    intro k
    simp only [g]
    rw [lintegral_indicator_const₀ (hA k)]
    refine (mul_le_mul' le_rfl (hmeas k)).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← Real.exp_natCast_mul, mul_comm (Real.exp _) (max C 1 * _), mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hsum : Summable fun k : ℕ => max C 1 * Real.exp (c/2) * Real.exp (-(c/2)) ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hbound : ∫⁻ ω, ENNReal.ofReal (Real.exp (c/2 * Y ω)) ∂P ≤
      ENNReal.ofReal (max C 1 * Real.exp (c/2) / (1 - Real.exp (-(c/2)))) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c/2 * Y ω)) ∂P
        ≤ ∫⁻ ω, ∑' k, g k ω ∂P := lintegral_mono hpt
      _ = ∑' k, ∫⁻ ω, g k ω ∂P :=
          lintegral_tsum fun k => aemeasurable_const.indicator₀ (hA k)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (max C 1 * Real.exp (c/2) * Real.exp (-(c/2)) ^ k) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (max C 1 * Real.exp (c/2) / (1 - Real.exp (-(c/2)))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ha (pow_nonneg hr0 k)) hsum,
            tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
          exact congrArg _ (div_eq_mul_inv _ _).symm
  have hnn : 0 ≤ᵐ[P] fun ω => Real.exp (c/2 * Y ω) :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hsm : AEStronglyMeasurable (fun ω => Real.exp (c/2 * Y ω)) P :=
    (Real.measurable_exp.comp_aemeasurable (hY.const_mul (c/2))).aestronglyMeasurable
  refine ⟨⟨hsm, (hasFiniteIntegral_iff_ofReal hnn).mpr
    (hbound.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hsm]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg ha (sub_nonneg.mpr hr1.le)) hbound

end TetrominoDeposition.Shells.SelectedInputs
