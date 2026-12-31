/-
Le Chen. From mean absolute separation to a pair's second moment. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairWidth.Target
import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.PairWidth

/-- Apply nonnegativity of variance to the absolute difference, so
the signed difference may have mean zero. -/
lemma jensen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {c : ℝ} (hc : 0 ≤ c) {L : ℕ}
    (h : c * Real.sqrt L ≤ ∫ ω, |X ω| ∂P) :
    c^2 * L ≤ ∫ ω, (X ω)^2 ∂P := by
  let Y := fun ω => |X ω|
  have hY : MemLp Y 2 P := by simpa only [Y, Real.norm_eq_abs] using hX.norm
  have hpos := variance_nonneg Y P
  rw [variance_eq_sub hY] at hpos
  change 0 ≤ (∫ ω, |X ω| ^ 2 ∂P) - (∫ ω, |X ω| ∂P) ^ 2 at hpos
  simp only [sq_abs] at hpos
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)] at hs
  exact hs.trans (sub_nonneg.mp hpos)

end TetrominoDeposition.Ring.PairWidth
