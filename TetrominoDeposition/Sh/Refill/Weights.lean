/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.NestedEvent
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

namespace Weights

-- The general estimate from Exchange/OptionsNestedModel.lean:, isolated here to avoid importing
-- the one-cell AxisZ construction.
/-- Cauchy–Schwarz against a weight, with the two bounds of the tests. -/
lemma weighted_schwarz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g s t : Ω → ℝ≥0∞}
    (hg : Measurable g) (hs : Measurable s) (ht : Measurable t) {τ K q : ℝ} (hτ : 0 ≤ τ)
    (hq : 0 < q) (h : 4*(τ*K) ≤ q^2)
    (h₁ : ∫⁻ ω, g ω * t ω ^ 2 ∂μ ≤ ENNReal.ofReal τ * ∫⁻ ω, g ω ∂μ)
    (h₂ : ∫⁻ ω, g ω * s ω ^ 2 ∂μ ≤ ENNReal.ofReal K * ∫⁻ ω, g ω ∂μ) :
    2 * ∫⁻ ω, g ω * (t ω * s ω) ∂μ ≤ ENNReal.ofReal q * ∫⁻ ω, g ω ∂μ := by
  have hw {u : Ω → ℝ≥0∞} (hu : Measurable u) :
      ∫⁻ ω, u ω ∂μ.withDensity g = ∫⁻ ω, g ω * u ω ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hg hu
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.withDensity g)
    (Real.HolderConjugate.two_two) ht.aemeasurable hs.aemeasurable
  simp only [Pi.mul_apply,ENNReal.rpow_ofNat] at hc
  rw [hw (u := fun ω => t ω * s ω) (ht.mul hs),hw (u := fun ω => t ω ^ 2) (ht.pow_const 2),
    hw (u := fun ω => s ω ^ 2) (hs.pow_const 2)] at hc
  set G := ∫⁻ ω, g ω ∂μ
  have hk : ENNReal.ofReal τ * ENNReal.ofReal K ≤ ENNReal.ofReal (q/2) ^ 2 := by
    rw [← ENNReal.ofReal_mul hτ,← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hb : ∫⁻ ω, g ω * (t ω * s ω) ∂μ ≤ ENNReal.ofReal (q/2) * G := by
    refine hc.trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    have h₃ : (∫⁻ ω, g ω * t ω ^ 2 ∂μ) * ∫⁻ ω, g ω * s ω ^ 2 ∂μ ≤
        (ENNReal.ofReal (q/2) * G) ^ (2:ℝ) := by
      calc _ ≤ (ENNReal.ofReal τ * G) * (ENNReal.ofReal K * G) := mul_le_mul' h₁ h₂
        _ = ENNReal.ofReal τ * ENNReal.ofReal K * G ^ 2 := by ring
        _ ≤ ENNReal.ofReal (q/2) ^ 2 * G ^ 2 := mul_le_mul_left hk _
        _ = _ := by rw [ENNReal.rpow_ofNat,mul_pow]
    refine (ENNReal.rpow_le_rpow h₃ (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  calc _ ≤ 2 * (ENNReal.ofReal (q/2) * G) := mul_le_mul_right hb _
    _ = ENNReal.ofReal q * G := by
      rw [← mul_assoc,← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num)]
      congr 2
      ring

variable {Ω A : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K τ q : ℝ}

lemma initial [IsProbabilityMeasure P] {I : Finset A} {s : A → Ω → ℝ≥0∞}
    (hs : ∀ z ∈ I, Measurable (s z)) (hK : 0 < K)
    (h : (∫⁻ ω, (∑ z ∈ I, s z ω)^2 ∂P) ≤ ENNReal.ofReal K) :
    ∑ z ∈ I, (2 * ∫⁻ ω, s z ω ∂P) ≤ ENNReal.ofReal (2*(1+K)) := by
  rw [← Finset.mul_sum,← lintegral_finsetSum _ hs,ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (by norm_num) hK.le,ENNReal.ofReal_ofNat,ENNReal.ofReal_one]
  apply mul_le_mul_right
  calc _ ≤ ∫⁻ ω, 1 + (∑ z ∈ I, s z ω)^2 ∂P := by
         refine lintegral_mono fun ω => ?_
         let a := ∑ z ∈ I, s z ω
         change a ≤ 1 + a^2
         rcases le_total a 1 with ha | ha
         · exact ha.trans le_self_add
         · rw [sq]
           exact (show a ≤ a*a from by simpa using mul_le_mul_right ha a).trans le_add_self
       _ ≤ _ := by
         rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
         exact add_le_add le_rfl h

lemma step {I : Finset A} {s : A → Ω → ℝ≥0∞} {f t : Ω → ℝ≥0∞}
    (hs : ∀ z ∈ I, Measurable (s z)) (hf : Measurable f) (ht : Measurable t)
    (hid : ∀ ω, t ω ^ 2 = t ω) (hτ : 0 ≤ τ) (hq : 0 < q) (h : 4*(τ*K) ≤ q^2)
    (h₁ : (∫⁻ ω, f ω * t ω ∂P) ≤ ENNReal.ofReal τ * ∫⁻ ω, f ω ∂P)
    (h₂ : (∫⁻ ω, f ω * (∑ z ∈ I, s z ω)^2 ∂P) ≤ ENNReal.ofReal K * ∫⁻ ω, f ω ∂P) :
    ∑ z ∈ I, (2 * ∫⁻ ω, f ω * (t ω * s z ω) ∂P) ≤ ENNReal.ofReal q * ∫⁻ ω, f ω ∂P := by
  rw [← Finset.mul_sum,← lintegral_finsetSum I (fun z hz => show Measurable (fun ω => f ω * (t ω * s z ω)) from hf.mul (ht.mul (hs z hz)))]
  simp only [← Finset.mul_sum]
  exact weighted_schwarz hf (Finset.measurable_fun_sum I hs) ht hτ hq h
    (by simpa only [hid] using h₁) h₂

lemma tolerance (hK : 0 < K) (hq : 0 < q) : ∃ τ : ℝ, 0 < τ ∧ 4*(τ*K) ≤ q^2 := by
  refine ⟨q^2/(4*K),by positivity,?_⟩
  exact le_of_eq (by field_simp)

end Weights

end TetrominoDeposition.Sh.Refill
