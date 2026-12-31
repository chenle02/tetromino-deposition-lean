/-
Le Chen. Moments from a stretched exponential tail, with an explicit constant. Used for the
first bond in L:mix-a5 (Book, Chapter 19).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

/-- The bound on the q-th moment under the tail C exp(-c r^β). -/
def stretchedMoment (C c β q : ℝ) : ℝ :=
  C * (q / β) * c ^ (-(q / β)) * Real.Gamma (q / β)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {C c β : ℝ}

lemma stretchedMoment_nonneg (hC : 0 ≤ C) (hc : 0 < c) (hβ : 0 < β) {q : ℝ} (hq : 0 < q) :
    0 ≤ stretchedMoment C c β q := by
  have := Real.Gamma_pos_of_pos (div_pos hq hβ)
  unfold stretchedMoment
  positivity

/-- **Every moment under a stretched exponential tail**, for any measure and any real order. -/
theorem stretched_lintegral (hZ : AEMeasurable Z P) (hC : 0 ≤ C) (hc : 0 < c) (hβ : 0 < β)
    (tail : ∀ r : ℝ, 0 < r → P {ω | r < |Z ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * r ^ β)))
    {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ q) ∂P ≤ ENNReal.ofReal (stretchedMoment C c β q) := by
  -- |Z|^β has a plain exponential tail
  set a := q / β with ha
  have ha0 : 0 < a := div_pos hq hβ
  have hi : IntegrableOn (fun s : ℝ => C * (s ^ (a-1) * Real.exp (-(c * s)))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a-1) (by linarith) one_pos hc
    simp only [Real.rpow_one, neg_mul] at this
    exact this.const_mul C
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun s : ℝ => C * (s ^ (a-1) * Real.exp (-(c * s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have := Real.rpow_nonneg (le_of_lt hs) (a-1)
    positivity
  have val : a * ∫ s in Ioi (0:ℝ), C * (s ^ (a-1) * Real.exp (-(c * s))) =
      stretchedMoment C c β q := by
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha0 hc, one_div,
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
    unfold stretchedMoment
    ring
  have pow (ω : Ω) : |Z ω| ^ q = (|Z ω| ^ β) ^ a := by
    rw [← Real.rpow_mul (abs_nonneg _), ha, mul_div_cancel₀ _ hβ.ne']
  simp_rw [pow]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (f := fun ω => |Z ω| ^ β)
    (.of_forall fun ω => by positivity)
    ((continuous_abs.measurable.comp_aemeasurable hZ).pow_const β) ha0, ← val,
    ENNReal.ofReal_mul ha0.le, ofReal_integral_eq_lintegral_ofReal hi h0]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun s hs => ?_) _
  have hs' : 0 < s := hs
  have level : {ω | s < |Z ω| ^ β} = {ω | s ^ β⁻¹ < |Z ω|} := by
    ext ω
    exact (Real.rpow_inv_lt_iff_of_pos hs'.le (abs_nonneg _) hβ).symm
  have h1 := tail (s ^ β⁻¹) (Real.rpow_pos_of_pos hs' _)
  rw [← Real.rpow_mul hs'.le, inv_mul_cancel₀ hβ.ne', Real.rpow_one, ← level] at h1
  refine (mul_le_mul_left h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), neg_mul]
  congr 1
  ring

/-- The same for natural orders and the Bochner integral. -/
theorem stretched_moment (hZ : AEMeasurable Z P) (hC : 0 ≤ C) (hc : 0 < c) (hβ : 0 < β)
    (tail : ∀ r : ℝ, 0 < r → P {ω | r < |Z ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * r ^ β)))
    {q : ℕ} (hq : 1 ≤ q) :
    Integrable (fun ω => |Z ω| ^ q) P ∧ ∫ ω, |Z ω| ^ q ∂P ≤ stretchedMoment C c β q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have bound := stretched_lintegral hZ hC hc hβ tail hq0
  simp only [Real.rpow_natCast] at bound
  have hm : AEStronglyMeasurable (fun ω => |Z ω| ^ q) P :=
    ((continuous_abs.measurable.comp_aemeasurable hZ).pow_const q).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[P] fun ω => |Z ω| ^ q := .of_forall fun ω => by positivity
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal h0).2 (bound.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal (stretchedMoment_nonneg hC hc hβ hq0) bound

/-- The tail may start at any level r₀ ≥ 0. The first factor grows to at least exp(c r₀^β). -/
theorem stretched_moment_from [IsProbabilityMeasure P] (hZ : AEMeasurable Z P) (hc : 0 < c)
    (hβ : 0 < β) {r₀ : ℝ} (tail : ∀ r : ℝ, 0 < r → r₀ ≤ r →
      P.real {ω | r < |Z ω|} ≤ C * Real.exp (-c * r ^ β)) {q : ℕ} (hq : 1 ≤ q) :
    Integrable (fun ω => |Z ω| ^ q) P ∧
      ∫ ω, |Z ω| ^ q ∂P ≤ stretchedMoment (max C (Real.exp (c * r₀ ^ β))) c β q := by
  refine stretched_moment hZ ((Real.exp_pos _).le.trans (le_max_right _ _)) hc hβ
    (fun r hr => ?_) hq
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
  by_cases h : r₀ ≤ r
  · exact (tail r hr h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · refine (measureReal_le_one (μ := P)).trans ?_
    have h1 : r ^ β ≤ r₀ ^ β := Real.rpow_le_rpow hr.le (not_le.1 h).le hβ.le
    have h2 : 1 ≤ Real.exp (c * r₀ ^ β) * Real.exp (-c * r ^ β) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end TetrominoDeposition.Mix
