/-
Le Chen. Statement only: the list of lower scores, L:mix-n-f07, repaired.
It replaces `UniformLowerScores` of Mix/LowerScoresTarget, which is false for the reason given
in Mix/ReturnEveryTarget: its paths are now asked for almost every point of every diagram with
the same fraction. The rest of the statement is unchanged. Book, Chapter 19.

The spaces and measures. There is one "almost every", in `EveryField` (Mix/ReturnEveryTarget):
almost every ω of the sample space T of a diagram Y, for the probability `Y.law` on T, for all T
and Y with `Y.α = X.α`. The integrals are over the sample space S of X, for `X.law`. The chance of
a test is taken with `fieldLaw X`, the image of `X.law` on `Counts × Noise`, of a measurable set of
box inputs only.
-/
module

public import TetrominoDeposition.Mix.LowerScoresTarget
public import TetrominoDeposition.Mix.ReturnEveryTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- L:mix-n-f07. The first clause is (E:mix-n-f07-1), raised to the power m. The second is the
list: at the length m = ⌈K b^(-4)⌉, for any K ≥ C₂, there is a tilt θ, and for every N ≥ C₁ b^(-2)
there are N whole lower scores z and N displacements x, at most H m in size, with mean score per
unit of time between g + b and g + 1.002 b. For each entry there is a test of the sites within H m
of the start. It has chance at least c m^(-5) Z_m(θ) exp(-θ z), and it gives a path with the
displacement x and a score in [z,z+1). The test is given at every start and in every slab of
length m, for x and for its mirror image -x, so that one entry serves for a path and for its
return. Entries may repeat. The same test serves every diagram with the fraction of X. -/
def UniformLowerScoresEvery.{v} : Prop :=
  ∃ Θ C c H C₁ C₂ : ℝ, 1 ≤ Θ ∧ 1 ≤ C ∧ 0 < c ∧ 1 ≤ H ∧ 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      let g : ℝ := X.speed 0
      (∀ (m : ℕ) (θ : ℝ), 1 ≤ m → 0 ≤ θ → θ ≤ Θ →
        Integrable (fun ω => Real.exp (θ * X.score 0 m 0 0 ω)) X.law ∧
        ∀ y : ℝ, 0 < y →
          Real.exp (m * (θ * (g + y) - stickyRate X y)) ≤ C * m * tiltMean X θ m) ∧
      ∀ b K : ℝ, 0 < b → b ≤ 1/2 → C₂ ≤ K →
        let m : ℕ := ⌈K * b^(-4:ℝ)⌉₊
        ∃ θ : ℝ, 0 < θ ∧ θ < Θ ∧ ∀ N : ℕ, C₁ * b^(-2:ℝ) ≤ N →
          ∃ z x : Fin N → ℤ,
            (g + b) * (m * N) ≤ ∑ i, (z i : ℝ) ∧ ∑ i, (z i : ℝ) ≤ (g + 1.002 * b) * (m * N) ∧
            (∀ i, |(x i : ℝ)| ≤ H * m) ∧
            ∀ (i : Fin N) (e : ℤ), e = 1 ∨ e = -1 → ∀ (s : Time) (y : ℤ),
              ∃ F : Set (closeSites y (H * m) → Time → ℕ × ℝ), MeasurableSet F ∧
                c * (m:ℝ)^(-5:ℝ) * tiltMean X θ m * Real.exp (-(θ * z i)) ≤
                  (fieldLaw X).real {p | fieldBox y (H * m) s m p ∈ F} ∧
                EveryField X fun p => fieldBox y (H * m) s m p ∈ F → ∃ (l : List ℤ) (q : ℝ),
                  NoiseRoute X.d p.1 p.2 s true (s + m) y l (y + e * x i) q ∧
                    (z i : ℝ) ≤ q ∧ q < z i + 1

/-- The repaired estimates for one field from the rate and the repaired list. -/
def UniformReturnSupplyEvery.{v} : Prop :=
  UniformStickyRate.{v} → UniformLowerScoresEvery.{v} → UniformReturnEvery.{v}

/-- The repaired list from the rate. -/
def LowerScoresSupplyEvery.{v} : Prop := UniformStickyRate.{v} → UniformLowerScoresEvery.{v}

end TetrominoDeposition.Mix
