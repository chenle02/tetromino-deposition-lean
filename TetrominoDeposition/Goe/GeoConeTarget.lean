/-
Le Chen. T5 of the short route, statements only: the cut of T5 into one estimate and two
consequences. The estimate is the spatial modulus with an explicit dependence on the offset.
-/
module

public import TetrominoDeposition.Goe.GeoEstimateTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe
namespace Geo

/-- **The modulus in a cone**, for one start and b consecutive ends, and for one end and b
consecutive starts. In a fixed cone about the ray the oscillation is at most C (J + u) √b, where J
is the distance from the ray in units of L^(2/3), and C does not depend on J. -/
def ConeModulus : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ (l a e : ℤ) (L b : ℕ) (J u : ℝ), 1 ≤ L → 1 ≤ b →
        (b : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ J → 1 ≤ u → |offset a L e| ≤ J →
        J * (L : ℝ) ^ (2 / 3 : ℝ) ≤ δ * L →
        μ {τ | ∃ j j' : ℤ, Reach a L j ∧ Reach a L j' ∧ j ∈ Icc e (e + b) ∧ j' ∈ Icc e (e + b) ∧
          C * (J + u) * √b < |centred (w τ) a l L j - centred (w τ) a l L j'|}
            ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
        μ {τ | ∃ i i' : ℤ, Reach i L e ∧ Reach i' L e ∧ i ∈ Icc a (a + b) ∧ i' ∈ Icc a (a + b) ∧
          C * (J + u) * √b < |centred (w τ) i l L e - centred (w τ) i' l L e|}
            ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- **The modulus in a window** from the modulus in a cone: `Crossing` reduces all starts of the
window to the two extreme ones. For L below a multiple of J³ there are boundedly many pairs, and
the point tails serve. -/
def ModulusFromCone : Prop := Crossing → PointTail → ConeModulus → LatticeModulus

/-- **The strip** from point tails and the modulus in a cone: cells of starts at distance j, with
the parameter u + |j|; far from the ray the point tails and a union over the pairs. -/
def StripFromCone : Prop := Crossing → PointTail → ConeModulus → LatticeStrip

end Geo
end TetrominoDeposition.Goe
