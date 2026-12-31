/-
Le Chen. T:goe-flat by the short route, statements only: the estimates on the lattice for the
geometric model in direction 1/3. Point tails, the strip in both variables, the spatial
modulus.
-/
module

public import TetrominoDeposition.Goe.GeoModelTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe
namespace Geo

/-- The label j can be reached from i in L steps. -/
def Reach (i : ℤ) (L : ℕ) (j : ℤ) : Prop := i ≤ j ∧ j ≤ i + L

/-- The displacement from the ray of slope 1/3, in units of L^(2/3). -/
def offset (i : ℤ) (L : ℕ) (j : ℤ) : ℝ := (j - i - L / 3) / (L : ℝ) ^ (2 / 3 : ℝ)

/-- The two quadratic bounds for one pair, in units of L^(1/3). -/
def InStrip (c C u : ℝ) (w : Weights) (i l : ℤ) (L : ℕ) (j : ℤ) : Prop :=
  -(C * offset i L j ^ 2 + C * u) * (L : ℝ) ^ (1 / 3 : ℝ) ≤ centred w i l L j ∧
    centred w i l L j ≤ (-(c * offset i L j ^ 2) + C * u) * (L : ℝ) ^ (1 / 3 : ℝ)

/-- **Point tails**, at every reachable pair. Far from the ray the lower bound is trivial,
since the centred passage is at least -3L. -/
def PointTail : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ (i l j : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → Reach i L j → 1 ≤ u →
        μ {τ | ¬ InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- **The lattice strip.** First the outputs in a cell of width L^(2/3) and all their inputs, then
the inputs in such a cell and all their outputs. -/
def LatticeStrip : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ (l e : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → 1 ≤ u →
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (j : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (i : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- **The spatial modulus.** For starts and ends in a window of J units about the ray from the
label a, the centred passage oscillates by at most C u √b over b consecutive ends, uniformly in
the starts, and over b consecutive starts, uniformly in the ends. -/
def LatticeModulus : Prop :=
  ∀ J : ℝ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ (l a e : ℤ) (L b : ℕ) (u : ℝ), 1 ≤ L → 1 ≤ b →
        (b : ℝ) ≤ (L : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ u →
        μ {τ | ∃ i j j' : ℤ, Reach i L j ∧ Reach i L j' ∧
          |(i : ℝ) - a| ≤ J * (L : ℝ) ^ (2 / 3 : ℝ) ∧
          |(e : ℝ) - a - L / 3| ≤ J * (L : ℝ) ^ (2 / 3 : ℝ) ∧
          j ∈ Icc e (e + b) ∧ j' ∈ Icc e (e + b) ∧
          C * u * √b < |centred (w τ) i l L j - centred (w τ) i l L j'|}
            ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
        μ {τ | ∃ i i' j : ℤ, Reach i L j ∧ Reach i' L j ∧
          |(e : ℝ) - a| ≤ J * (L : ℝ) ^ (2 / 3 : ℝ) ∧
          |(j : ℝ) - a - L / 3| ≤ J * (L : ℝ) ^ (2 / 3 : ℝ) ∧
          i ∈ Icc e (e + b) ∧ i' ∈ Icc e (e + b) ∧
          C * u * √b < |centred (w τ) i l L j - centred (w τ) i' l L j|}
            ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- **Crossing.** For ordered starts and ordered ends, all four pairs reachable, the two
uncrossed passages are together at least the two crossed ones. No probability. -/
def Crossing : Prop :=
  ∀ (w : Weights) (i i' l j j' : ℤ) (L : ℕ), i ≤ i' → j ≤ j' →
    Reach i L j → Reach i' L j' → Reach i L j' → Reach i' L j →
    centred w i l L j' + centred w i' l L j ≤ centred w i l L j + centred w i' l L j'

end Geo
end TetrominoDeposition.Goe
