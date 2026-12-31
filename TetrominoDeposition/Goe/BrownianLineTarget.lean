/-
Le Chen. Two-sided Brownian motion for the proof of T:goe-flat, statements only: existence,
the maximal bound, growth, the change of drift on an interval, and small values with positive
probability. Every rate V is allowed, except in the change of drift, which needs V > 0. Book,
Chapter 18.
-/
module

public import TetrominoDeposition.Goe.ReferenceTarget
public import Mathlib.Topology.Bornology.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

/-- For every rate there is a two-sided Brownian motion. -/
def LineExistence : Prop :=
  ∀ V : ℝ≥0, ∃ (S : Type) (_ : MeasurableSpace S) (Q : Measure S) (B : S → ℝ → ℝ),
    IsProbabilityMeasure Q ∧ LineBrownian Q V B

/-- **The maximal bound.** On an interval [x,y] the motion moves by more than b from its value at
an end with probability at most 2 exp(-b²/(2V(y-x))). Each end is a clause. -/
def LineMaximal : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (V : ℝ≥0)
    (B : S → ℝ → ℝ), LineBrownian Q V B → ∀ x y b : ℝ, x ≤ y → 0 ≤ b →
      Q {σ | ∃ z ∈ Icc x y, b < |B σ z - B σ x|} ≤
          ENNReal.ofReal (2 * Real.exp (-(b ^ 2 / (2 * V * (y - x))))) ∧
        Q {σ | ∃ z ∈ Icc x y, b < |B σ z - B σ y|} ≤
          ENNReal.ofReal (2 * Real.exp (-(b ^ 2 / (2 * V * (y - x)))))

/-- **Growth.** For every length r and every site x, off an event of probability C e^(-u), the
motion moves by at most C √u (√r + |z - x|/√r) from x to z, for all z together. The constant
depends on the rate only. Also B(z)/z tends to zero almost surely as |z| → ∞. -/
def LineGrowth : Prop :=
  ∀ V : ℝ≥0, ∃ C : ℝ, 0 < C ∧ ∀ (S : Type) [MeasurableSpace S] (Q : Measure S)
    [IsProbabilityMeasure Q] (B : S → ℝ → ℝ), LineBrownian Q V B →
      (∀ r x u : ℝ, 0 < r → 1 ≤ u →
        Q {σ | ∃ z : ℝ, C * √u * (√r + |z - x| / √r) < |B σ z - B σ x|} ≤
          ENNReal.ofReal (C * Real.exp (-u))) ∧
      ∀ᵐ σ ∂Q, Tendsto (fun z => B σ z / z) (Bornology.cobounded ℝ) (𝓝 0)

/-- The density exp((p/V)(H(b) - H(a)) - (b-a)p²/(2V)) of a path H. On [-L,L] it is the density
Z of the book. -/
def driftWeight (V : ℝ≥0) (p a b : ℝ) (H : ℝ → ℝ) : ℝ :=
  Real.exp (p / V * (H b - H a) - (b - a) * p ^ 2 / (2 * V))

/-- The point of [a,b] nearest to x. -/
def clampTo (a b x : ℝ) : ℝ := max a (min b x)

/-- **The change of drift on an interval.** Under the density above the motion has the law of the
motion with the drift p added on [a,b] and none outside. The path is pinned at zero, so the
added function is too. -/
def LineDrift : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (V : ℝ≥0)
    (B : S → ℝ → ℝ), 0 < V → LineBrownian Q V B → ∀ p a b : ℝ, a ≤ b →
      (Q.withDensity fun σ => ENNReal.ofReal (driftWeight V p a b (B σ))).map B =
        Q.map fun σ x => B σ x + p * (clampTo a b x - clampTo a b 0)

/-- **Small values.** With positive probability |B(x)| ≤ δ(1 + x²) for every x. -/
def LineSmall : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (V : ℝ≥0)
    (B : S → ℝ → ℝ), LineBrownian Q V B → ∀ δ : ℝ, 0 < δ →
      0 < Q {σ | ∀ x : ℝ, |B σ x| ≤ δ * (1 + x ^ 2)}

/-- The five facts. -/
def LineFacts : Prop := LineExistence ∧ LineMaximal ∧ LineGrowth ∧ LineDrift ∧ LineSmall

end TetrominoDeposition.Goe
