/-
Le Chen. T:goe-flat by the short route, statements only: one layer and the reverse array of
the geometric model, its mean, and its passages as rows. The deterministic layer is that of
the exponential model.
-/
module

public import TetrominoDeposition.Goe.ExpArrayTarget
public import TetrominoDeposition.Goe.GeoModelTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### The laws -/

/-- The geometric law of ratio s on 0, 1, 2, ..., as a law on the line: j has mass (1-s) s^j. -/
def geoLaw (s : ℝ) : Measure ℝ :=
  Measure.sum fun j : ℕ => ENNReal.ofReal ((1 - s) * s ^ j) • Measure.dirac (j : ℝ)

/-- The law of A - B for independent A and B of ratios a and b. -/
def geoStep (a b : ℝ) : Measure ℝ := ((geoLaw a).prod (geoLaw b)).map fun p => p.1 - p.2

/-- The two edge ratios of a stationary row: both in (0,1), with product 1/2. -/
def EdgeRatios (a b : ℝ) : Prop := 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ a * b = 1 / 2

/-- The start is pinned at zero with increments of law geoStep a b, the weights are fair, and
all increments and weights together are independent. The counterpart of `StationaryStart`. -/
structure GeoStart {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ)
    (W : Ω → ℤ → ℝ) (η : Ω → ℕ → ℤ → ℝ) : Prop where
  pinned : ∀ ω, W ω 0 = 0
  step : ∀ i, HasLaw (fun ω => diff (W ω) i) (geoStep a b) P
  weight : ∀ k i, HasLaw (fun ω => η ω k i) (geoLaw (1 / 2)) P
  independent : iIndepFun
    (fun (s : ℤ ⊕ ℕ × ℤ) ω => Sum.elim (diff (W ω)) (fun p => η ω p.1 p.2) s) P

/-! ### Targets -/

/-- The difference and the minimum of the two edges are independent, and the minimum is fair. -/
def GeoSplit : Prop :=
  ∀ a b : ℝ, EdgeRatios a b →
    ((geoLaw a).prod (geoLaw b)).map (fun p => (p.1 - p.2, min p.1 p.2)) =
      (geoStep a b).prod (geoLaw (1 / 2))

/-- One layer with fair weights on a stationary row, as in `RowRegroupTarget`. -/
def GeoRegroup : Prop :=
  ∀ a b : ℝ, EdgeRatios a b →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W E : Ω → ℤ → ℝ),
      TwoRows P (geoStep a b) (geoLaw (1 / 2)) (fun ω => diff (W ω)) E →
        TwoRows P (geoLaw a) (geoLaw b)
          (fun ω i => up (W ω) (E ω) i - W ω i) (fun ω i => up (W ω) (E ω) i - W ω (i + 1)) ∧
        TwoRows P (geoStep a b) (geoLaw (1 / 2))
          (fun ω => diff (up (W ω) (E ω))) (fun ω => back (W ω) (E ω))

/-- **The reverse array**, as in `ReverseArrayTarget`. -/
def GeoReverseArray : Prop :=
  ∀ a b : ℝ, EdgeRatios a b →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Ω → ℤ → ℝ) (η : Ω → ℕ → ℤ → ℝ), GeoStart P a b W η → ∀ l : ℕ,
        (∀ i, HasLaw (fun ω => diff (rows (W ω) (η ω) l) i) (geoStep a b) P) ∧
        (∀ (k : Fin l) (i : ℤ), HasLaw (fun ω => backs (W ω) (η ω) k i) (geoLaw (1 / 2)) P) ∧
        iIndepFun (fun (s : ℤ ⊕ Fin l × ℤ) ω =>
          Sum.elim (diff (rows (W ω) (η ω) l)) (fun p => backs (W ω) (η ω) p.1 p.2) s) P

/-- **The mean of a row**: a / (1-a) for each layer, and the mean of an increment for each site. -/
def GeoRowMean : Prop :=
  ∀ a b : ℝ, EdgeRatios a b →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Ω → ℤ → ℝ) (η : Ω → ℕ → ℤ → ℝ), GeoStart P a b W η → ∀ (l : ℕ) (i : ℤ),
        Integrable (fun ω => rows (W ω) (η ω) l i) P ∧
        ∫ ω, rows (W ω) (η ω) l i ∂P = l * (a / (1 - a)) + i * (a / (1 - a) - b / (1 - b))

/-! ### Passages as rows

The rows of the exponential model read the sites i and i + 1, and the passage reads the labels j
and j - 1. So the site i stands for the label -i. In these sites the edge that keeps the label
is the first edge, of ratio 2/3 in direction 1/3, and the other edge has ratio 3/4. -/

/-- The weights of the level k + 1 as the layer k. -/
def layersOf (w : Weights) (k : ℕ) (i : ℤ) : ℝ := w (-i, k + 1)

/-- The row after L layers is the maximum over the starts, for the very same weights. -/
def RowMaximum : Prop :=
  ∀ (W : ℤ → ℝ) (w : Weights) (L : ℕ) (j : ℤ),
    IsGreatest ((fun i => W (-i) + passage w i 0 L j) '' Icc (j - L) j)
      (rows W (layersOf w) L (-j))

end Geo
end TetrominoDeposition.Goe
