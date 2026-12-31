/-
Le Chen. The bin prefactor at a fixed multiple of the tilted scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalExcess

/-- Absorb both the number of bins and the product of their costs. -/
lemma bin_prefactor {C C₁ d K z : ℝ} {m : ℕ}
    (hC : 0 < C) (h₁ : 0 < C₁) (hm : 1 ≤ m) (hz : 1 ≤ z)
    (hK : 2 + C₁ ≤ d*K) :
    C*m*C₁^m ≤ Real.exp (d*m*(z*K)) * (C * Real.exp (-z)) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have em : (m:ℝ) ≤ Real.exp m := by linarith only [Real.add_one_le_exp (m:ℝ)]
  have ep : C₁^m ≤ Real.exp ((m:ℝ)*C₁) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ h₁.le (by linarith only [Real.add_one_le_exp C₁]) _
  have ez : (m:ℝ) + m*C₁ + z ≤ d*m*(z*K) := by
    calc
      _ ≤ (1+C₁) * (m*z) + m*z := by
        have hu := mul_le_mul_of_nonneg_left hz (show 0 ≤ (1+C₁)*m by positivity)
        have hv := mul_le_mul_of_nonneg_right hm' (zero_le_one.trans hz)
        linarith only [hu,hv]
      _ = (2+C₁)*(m*z) := by ring
      _ ≤ d*K*(m*z) := mul_le_mul_of_nonneg_right hK
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hz))
      _ = _ := by ring
  rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul em ep (by positivity)
    (Real.exp_pos _).le).trans ?_) hC.le
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [ez]

/-- The measurable exponential majorant suffices even on an arbitrary event. -/
lemma bin_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → ℝ} {E : Set Ω} {θ R U : ℝ} (hU : 0 ≤ U) (hm : Measurable H)
    (he : ∀ᵐ ω ∂P, ω ∈ E → R ≤ θ * H ω)
    (hb : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * H ω)) ∂P) ≤ ENNReal.ofReal U) :
    Real.exp R * P.real E ≤ U := by
  have hn : 0 ≤ᵐ[P] fun ω => Real.exp (θ * H ω) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hf : Measurable (fun ω => Real.exp (θ * H ω)) :=
    Real.measurable_exp.comp (measurable_const.mul hm)
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hn).mp
    (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hu := mul_meas_ge_le_integral_of_nonneg hn hi (Real.exp R)
  refine (mul_le_mul_of_nonneg_left (real_event_le ?_) (Real.exp_pos R).le).trans
    (hu.trans ?_)
  · filter_upwards [he] with ω hw hω
    exact Real.exp_le_exp.mpr (hw hω)
  · rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hU)

end TetrominoDeposition.Cell.PhysicalExcess
