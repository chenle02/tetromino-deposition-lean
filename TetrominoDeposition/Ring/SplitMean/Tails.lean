/-
Le Chen. Comparing priced maxima by their strict tails on two spaces. Book, Chapter 17.
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.SplitMean

/-- Subtract the same deterministic floor on both probability spaces.
In particular the prices need not be positive or bounded by a fixed scale. -/
lemma compare_tails {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S']
    {P : Measure S} [IsProbabilityMeasure P] {Q : Measure S'} [IsProbabilityMeasure Q]
    {X : S → ℝ} {Y : S' → ℝ} {c : ℝ}
    (hx : Integrable X P) (hy : Integrable Y Q)
    (lx : ∀ ω, c ≤ X ω) (ly : ∀ ω, c ≤ Y ω)
    (h : ∀ a : ℝ, P {ω | a < X ω} ≤ Q {ω | a < Y ω}) :
    (∫ ω, X ω ∂P) ≤ ∫ ω, Y ω ∂Q := by
  have hx' : Integrable (fun ω => X ω - c) P := hx.sub (integrable_const c)
  have hy' : Integrable (fun ω => Y ω - c) Q := hy.sub (integrable_const c)
  have nx : 0 ≤ᵐ[P] (fun ω => X ω - c) := .of_forall fun ω => sub_nonneg.mpr (lx ω)
  have ny : 0 ≤ᵐ[Q] (fun ω => Y ω - c) := .of_forall fun ω => sub_nonneg.mpr (ly ω)
  suffices (∫ ω, X ω - c ∂P) ≤ ∫ ω, Y ω - c ∂Q by
    simpa only [integral_sub hx (integrable_const c), integral_sub hy (integrable_const c),
      integral_const, probReal_univ, one_smul, sub_le_sub_iff_right] using this
  rw [integral_eq_lintegral_of_nonneg_ae nx hx'.1, integral_eq_lintegral_of_nonneg_ae ny hy'.1]
  apply ENNReal.toReal_mono hy'.lintegral_lt_top.ne
  rw [lintegral_eq_lintegral_meas_lt P nx hx'.aemeasurable,
    lintegral_eq_lintegral_meas_lt Q ny hy'.aemeasurable]
  refine lintegral_mono fun a => ?_
  simpa only [lt_sub_iff_add_lt] using h (a + c)

end TetrominoDeposition.Ring.SplitMean
