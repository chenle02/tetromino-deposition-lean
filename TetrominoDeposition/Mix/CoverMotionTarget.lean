/-
Second statement batch (motion, general spatial slope tests, and plain bounds),
statements only.
- Motion winners are winners of the WHOLE flat age `t`, tested on the first `r`
  units traced backwards: `p.2.2 + X.score 0 (t - r) 0 p.2.1 = X.score 0 t 0 y` (as in
  `L:power-segment` and `Cell.Traced.Strayed`), not winners of the interval `(t - r, t]`.
- Loss exponents `D` and `p` are chosen before `om` (independent of `ω`).
- The plain first-power bounds of `L:mix-cover` (closing bound) and `L:mix-a12`
  are `UniformSpatialPlain` and `UniformMotionPlain`. Book, Chapter 19: `L:mix-cover`
  (`E:mix-20` and the closing bound) and `L:mix-a12` (local test and closing bound).
  Sticky units throughout; constants before the fraction; tests before the clock space;
  explicit ages. Statements only; no proof claimed.
-/
module

public import TetrominoDeposition.Mix.SetGainTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

/-- MOTION test of `L:mix-a12` on a local cover. The loss exponent `D` is chosen before
`om` (`0 < D`, independent of `om` and `α`). For `0 < om < 1`, constants `C, c, V` with
`1 ≤ V` are chosen before the fraction, then `δ ∈ (0, 1]`. At sticky age `t` and recent
duration `r` (`1 ≤ r ≤ t`), for the specified output site `y`, dyadic scales are
`R₀ e = 2^e r` and box radii `Rd e = V * R₀ e`. Each test `F e` is a measurable set of the
box input over `closeSites y (Rd e)` and time `[t - Rd e, t]` (chosen before the space `S`).
On a full set of `X.law`, if some winner route of the whole flat age `t` from `(y, t)` —
a route `p` in `noiseRoutes` on the sticky clocks over `(t - r, t]` whose reward plus the
earlier flat score at its cut site equals `X.score 0 t 0 y` — has recent displacement
`|p.2.1 - y| > δ r` or recent centred reward `|Q - r * X.speed 0| > δ r` (with `Q = p.2.2`
including the S centring of `sNoise`), then `ω` lies in some `box e`. Each box has
probability at most `C * exp (-(c * δ ^ D * R₀ e ^ (1 - om)))`. -/
def UniformMotionCover.{v} : Prop :=
  ∃ D : ℝ, 0 < D ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ C c V : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ V ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∀ (t r : Time) (y : ℤ), 1 ≤ (r : ℝ) → r ≤ t →
          let R₀ : ℕ → ℝ := fun e => 2 ^ e * (r : ℝ)
          let Rd : ℕ → ℝ := fun e => V * R₀ e
          ∃ F : (e : ℕ) → Set (closeSites y (Rd e) → Time → ℕ × ℝ), (∀ e, MeasurableSet (F e)) ∧
            ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
              let box : (e : ℕ) → Set S := fun e =>
                {ω | boxInput (eClocks X) (sNoise X) (closeSites y (Rd e)) (t - (Rd e).toNNReal) t ω ∈ F e}
              (∀ᵐ ω ∂X.law, (∃ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) t y,
                  p.2.2 + X.score 0 (↑(t - r)) 0 p.2.1 ω = X.score 0 (t : ℝ) 0 y ω ∧
                    (δ * (r : ℝ) < |(p.2.1 : ℝ) - (y : ℝ)| ∨
                      δ * (r : ℝ) < |p.2.2 - (r : ℝ) * X.speed 0|)) → ∃ e, ω ∈ box e) ∧
              ∀ e, X.law.real (box e) ≤ C * Real.exp (-(c * δ ^ D * R₀ e ^ (1 - om)))

/-- Spatial test of `L:mix-cover` (E:mix-20 in the absorbed pure-exponential form of
`L:mix-a12`) for slope `0 < b ≤ 1` and allowance `x ≥ 0`. The loss exponent `p` is chosen
before `om` (`0 < p`, independent of `om` and `α`); `C, c` depend on `om` alone. At sticky
age `t` and site `i`, for distance `1 ≤ m` and allowance `0 ≤ x`, `Y = m + x` and dyadic
radii `R e = 2 ^ e * Y`. The tests are measurable sets of `boxInput` on `closeSites i (R e)`
and `(t - R e, t]` chosen before the space. If some site `j` with `|j - i| ≤ m` has sticky
flat height difference strictly above `b * m + x`, then one test fails; each test has
probability at most `C * exp (-(c * b ^ p * (R e) ^ (1 - om)))`. -/
def UniformSpatialSlope.{v} : Prop :=
  ∃ p : ℝ, 0 < p ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → ∀ b : ℝ, 0 < b → b ≤ 1 →
        ∀ (t : Time) (i : ℤ) (m : ℕ), 1 ≤ m → ∀ x : ℝ, 0 ≤ x →
          let Y : ℝ := (m : ℝ) + x
          let R : ℕ → ℝ := fun e => (2 : ℝ) ^ e * Y
          ∃ F : (e : ℕ) → Set (closeSites i (R e) → Time → ℕ × ℝ), (∀ e, MeasurableSet (F e)) ∧
            ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
              let box : (e : ℕ) → Set S := fun e =>
                {ω | boxInput (eClocks X) (sNoise X) (closeSites i (R e)) (t - (R e).toNNReal) t ω ∈ F e}
              (∀ᵐ ω ∂X.law, (∃ j : ℤ, |j - i| ≤ m ∧
                b * (m : ℝ) + x < |X.score 0 (t : ℝ) 0 j ω - X.score 0 (t : ℝ) 0 i ω|) →
                ∃ e, ω ∈ box e) ∧
              ∀ e, X.law.real (box e) ≤ C * Real.exp (-(c * b ^ p * (R e) ^ (1 - om)))

/-- Plain first-power closing bound of `L:mix-cover` (Chapter 19): `F * exp (-(k/2) * b ^ D_1 *
Y)` with `Y = m + x`. The constants `C, c, p` (`p` playing `D_1`) are chosen before `b`,
before `α` and before the space, and depend on none of `b`, `m`, `x`, `α`. Same symmetric `|j
- i| ≤ m` failure set as `UniformSpatialSlope`. -/
def UniformSpatialPlain.{v} : Prop :=
  ∃ C c p : ℝ, 0 < C ∧ 0 < c ∧ 0 < p ∧
    ∀ α : unitInterval, 0 < (α : ℝ) → ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∀ (t : Time) (i : ℤ) (m : ℕ), 1 ≤ m → ∀ x : ℝ, 0 ≤ x →
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
          X.law.real {ω | ∃ j : ℤ, |j - i| ≤ m ∧
            b * (m : ℝ) + x < |X.score 0 (t : ℝ) 0 j ω - X.score 0 (t : ℝ) 0 i ω|} ≤
            C * Real.exp (-(c * b ^ p * ((m : ℝ) + x)))

/-- Plain first-power motion bound of `L:mix-a12` (Chapter 19): failure probability at most `F_* *
exp (-k_* * δ ^ D_2 * r / 2)` for the first `r` units traced backwards from `(y, t)` of
winners of the whole flat age `t` (same winner condition as `UniformMotionCover`). Constants
`D, C, c` (`D` playing `D_2`) are chosen before `δ` and before `α`. -/
def UniformMotionPlain.{v} : Prop :=
  ∃ D C c : ℝ, 0 < D ∧ 0 < C ∧ 0 < c ∧
    ∀ α : unitInterval, 0 < (α : ℝ) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ (t r : Time) (y : ℤ), 1 ≤ (r : ℝ) → r ≤ t →
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
          X.law.real {ω | ∃ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) t y,
              p.2.2 + X.score 0 (↑(t - r)) 0 p.2.1 ω = X.score 0 (t : ℝ) 0 y ω ∧
                (δ * (r : ℝ) < |(p.2.1 : ℝ) - (y : ℝ)| ∨
                  δ * (r : ℝ) < |p.2.2 - (r : ℝ) * X.speed 0|)} ≤
            C * Real.exp (-(c * δ ^ D * (r : ℝ) / 2))

end TetrominoDeposition.Mix
