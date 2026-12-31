/-
Le Chen. A finite uniform constant for one additional moment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

def sumBound (p : ℕ) (K A : ℝ≥0∞) (M : ℕ) : ℝ≥0∞ :=
  A * ((M:ℝ≥0∞) * (2^p * (K + (M:ℝ≥0∞)^p)))

lemma sumBound_lt_top (p : ℕ) {K A : ℝ≥0∞} (hK : K < ∞) (hA : A < ∞) (M : ℕ) :
    sumBound p K A M < ∞ := by
  have hm := ENNReal.natCast_lt_top M
  exact ENNReal.mul_lt_top hA (ENNReal.mul_lt_top hm
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
      (ENNReal.add_lt_top.mpr ⟨hK,ENNReal.pow_lt_top hm⟩)))

private lemma pack_power (x y : ℝ≥0∞) (p : ℕ) :
    (x+y)^p ≤ 2^p * (x^p+y^p) := by
  rcases le_total x y with h|h
  · calc
      _ ≤ (2*y)^p := pow_le_pow_left₀ bot_le (by rw [two_mul]; exact add_le_add h le_rfl) p
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left bot_le) bot_le
  · calc
      _ ≤ (2*x)^p := pow_le_pow_left₀ bot_le (by rw [two_mul]; exact add_le_add le_rfl h) p
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right bot_le) bot_le

lemma shifted_moment {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {H : Set Ω} {g : Ω → ℝ≥0∞} {p : ℕ} {K : ℝ≥0∞} (hg : Measurable g)
    (h : (∫⁻ w in H, g w ^ p ∂ρ) ≤ K * ρ H) (m : ℝ≥0∞) :
    (∫⁻ w in H, (g w + m)^p ∂ρ) ≤ 2^p * (K + m^p) * ρ H := by
  calc
    _ ≤ ∫⁻ w in H, 2^p * (g w ^ p + m^p) ∂ρ :=
      lintegral_mono fun w => pack_power (g w) m p
    _ ≤ _ := by
      have hm : Measurable (fun w => g w ^ p + m^p) :=
        (hg.pow_const p).add measurable_const
      rw [lintegral_const_mul _ hm, lintegral_add_left (hg.pow_const p),
        setLIntegral_const, mul_assoc, add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add h le_rfl) bot_le

end TetrominoDeposition.Shells.Count
