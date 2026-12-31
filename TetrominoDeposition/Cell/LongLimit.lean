/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.MissLimit
public import TetrominoDeposition.Cell.SpeedLowerClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t a : Time} {v ε β d δ : ℝ} {T : ℕ} {m : ℕ} {x y : ℤ} {g : Mark}

open scoped Topology

lemma probability_above_mean {X : Ω → ℝ} (hi : Integrable X P)
    (v : ℝ) (hβ : 0 < β) :
    P.real {ω | v+β < X ω} ≤ (∫ ω, |X ω - v| ∂P) / β := by
  have ha : Integrable (fun ω => |X ω - v|) P := (hi.sub (integrable_const v)).abs
  rw [le_div_iff₀ hβ,mul_comm]
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ha β
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hβ.le) h
  intro ω hw
  change v + β < X ω at hw
  exact (show β ≤ X ω - v by linarith).trans (le_abs_self _)

lemma long_limit (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (hβ : 0 < β) :
    Tendsto (fun T : ℕ => P.real (longEvent N B side u (lineSpeed P N B side u) β T))
      atTop (𝓝 0) := by
  have e := ((mean_limit h side u 0).comp (reserve_tends β)).div_const β
  rw [zero_div] at e
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun T =>
    probability_above_mean (ratio_integrable h side u 0 (reserveTime β T)) _ hβ) e

end TetrominoDeposition.Cell
