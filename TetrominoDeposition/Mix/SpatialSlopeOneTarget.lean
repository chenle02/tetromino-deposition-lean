/- `b = 1` restriction of the `UniformSpatialSlope` (`Mix/CoverMotionTarget.lean`), stated as its
own target (B1 needs the spatial test at slope one first, from the `KSecantInput` and
`uniformScore`). Literally the body of `UniformSpatialSlope` at `b = 1` (same `p` before `om`, same
`Y`, `R`, `box` and decay with `b` replaced by `1`). Statements only; no proof of
`UniformSpatialSlopeOne` is claimed here. -/
module

public import TetrominoDeposition.Mix.CoverMotionTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- Spatial test of `L:mix-cover` at slope `b = 1` and allowance `x ≥ 0` (B1 form).
Exponent `p` is chosen before `om` (`0 < p`, independent of `om` and `α`). At sticky age
`t` and site `i`, for `1 ≤ m` and `0 ≤ x`, `Y = m + x`, `R e = 2^e * Y`, and the tests are
measurable sets of `boxInput` on `closeSites i (R e)` over `(t - R e, t]` chosen before the
space. Failure of `|X.score 0 t 0 j - X.score 0 t 0 i| ≤ 1 * m + x` at some `|j - i| ≤ m`
implies one test fails, and `P(box e) ≤ C * exp (-(c * 1 ^ p * (R e) ^ (1 - om)))`. -/
def UniformSpatialSlopeOne.{v} : Prop :=
  ∃ p : ℝ, 0 < p ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ α : unitInterval, 0 < (α : ℝ) →
        ∀ (t : Graphical.Time) (i : ℤ) (m : ℕ), 1 ≤ m → ∀ x : ℝ, 0 ≤ x →
          let Y : ℝ := (m : ℝ) + x
          let R : ℕ → ℝ := fun e => (2 : ℝ) ^ e * Y
          ∃ F : (e : ℕ) → Set (closeSites i (R e) → Graphical.Time → ℕ × ℝ), (∀ e, MeasurableSet (F e)) ∧
            ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
              let box : (e : ℕ) → Set S := fun e =>
                {ω | boxInput (eClocks X) (sNoise X) (closeSites i (R e)) (t - (R e).toNNReal) t ω ∈ F e}
              (∀ᵐ ω ∂X.law, (∃ j : ℤ, |j - i| ≤ m ∧
                (1 : ℝ) * (m : ℝ) + x < |X.score 0 (t : ℝ) 0 j ω - X.score 0 (t : ℝ) 0 i ω|) →
                ∃ e, ω ∈ box e) ∧
              ∀ e, X.law.real (box e) ≤ C * Real.exp (-(c * (1 : ℝ) ^ p * (R e) ^ (1 - om)))

end TetrominoDeposition.Mix
