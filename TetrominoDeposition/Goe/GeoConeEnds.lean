/-
Le Chen. ConeModulus, statement of an internal step: the modulus in a cone for one start and b
consecutive ends. The half with one end and b consecutive starts follows by a half turn of the
weights. This is the first clause of `ConeModulus`, word for word.
-/
module

public import TetrominoDeposition.Goe.GeoConeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe
namespace Geo

/-- The modulus in a cone, for one start and b consecutive ends. -/
def EndsInCone : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ (l a e : ℤ) (L b : ℕ) (J u : ℝ), 1 ≤ L → 1 ≤ b →
        (b : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ J → 1 ≤ u → |offset a L e| ≤ J →
        J * (L : ℝ) ^ (2 / 3 : ℝ) ≤ δ * L →
        μ {τ | ∃ j j' : ℤ, Reach a L j ∧ Reach a L j' ∧ j ∈ Icc e (e + b) ∧ j' ∈ Icc e (e + b) ∧
          C * (J + u) * √b < |centred (w τ) a l L j - centred (w τ) a l L j'|}
            ≤ ENNReal.ofReal (C * Real.exp (-u))

end Geo
end TetrominoDeposition.Goe
