/-
Le Chen. Integrating an ordering of strict tails. Book, Chapter 17.
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.WeakSign

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

lemma mean_le_of_tails (hx : Integrable X P) (hy : Integrable Y P)
    (nx : 0 ≤ᵐ[P] X) (ny : 0 ≤ᵐ[P] Y)
    (h : ∀ a : ℝ, P {ω | a < X ω} ≤ P {ω | a < Y ω}) :
    (∫ ω, X ω ∂P) ≤ ∫ ω, Y ω ∂P := by
  rw [integral_eq_lintegral_of_nonneg_ae nx hx.1, integral_eq_lintegral_of_nonneg_ae ny hy.1]
  apply ENNReal.toReal_mono hy.lintegral_lt_top.ne
  rw [lintegral_eq_lintegral_meas_lt P nx hx.aemeasurable,
    lintegral_eq_lintegral_meas_lt P ny hy.aemeasurable]
  exact lintegral_mono h

end TetrominoDeposition.Ring.WeakSign
