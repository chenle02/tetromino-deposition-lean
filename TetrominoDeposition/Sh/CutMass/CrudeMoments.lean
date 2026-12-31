/- Le Chen. B2–B4, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Moments
public import TetrominoDeposition.Mix.NearCuts.Moments

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Polynomial

/-- The same constant works after either normalization. The hypothesis only
requires a measurable version, since cut readers agree on good clocks. -/
lemma of_tails {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ) (A : ℝ), 0 < A → AEStronglyMeasurable X P →
      (∀ y : ℝ, 0 ≤ y →
        P.real {ω | 10^12 * A * (1+y)^4 < ‖X ω‖} ≤ 300 * Real.exp (-2*y)) →
      Bound P X p (C * A) := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨B,hB,h⟩ := Mix.NearCuts.moment_of_tails.{u} hp
  refine ⟨B^(1/p) * 10^12, by positivity, ?_⟩
  intro Ω _ P _ X A hA hX ht
  let K := (10:ℝ)^12 * A
  have hK : 0 < K := by unfold K; positivity
  have hi := h P (fun ω => ‖hX.mk X ω‖ₑ) K 1 hX.measurable_mk.eNorm hK le_rfl (by
    intro y hy
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (ht y hy)
    apply le_of_eq
    unfold Measure.real
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [hω, ← ofReal_norm]
    rw [← not_le, ENNReal.ofReal_le_ofReal_iff (by positivity), not_le])
  have hZ : (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤ ENNReal.ofReal ((B^(1/p) * K)^p) := by
    rw [Real.mul_rpow (by positivity) hK.le, ← Real.rpow_mul hB.le,
      one_div_mul_cancel hp'.ne',Real.rpow_one]
    rw [Real.one_rpow, mul_one] at hi
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hi
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [hω]
  have hn : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (B^(1/p) * K) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp')
      ENNReal.ofReal_ne_top hX, ENNReal.toReal_ofReal hp'.le]
    exact Mix.NearCuts.lpSize_le (Z := fun ω => ‖X ω‖ₑ) hp (by positivity) hZ
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hp').ne').mpr
    (hn.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  rw [← toReal_eLpNorm, mul_assoc _ ((10:ℝ)^12)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans
    (ENNReal.toReal_ofReal (by positivity)).le

end Polynomial

end TetrominoDeposition.Sh.Cuts.Parts
