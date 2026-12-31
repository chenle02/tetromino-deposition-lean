/-
Le Chen. The part without a model. From rare bad radii of a pair (system, fresh
copy) to rare radii of large conditional failure. Book, Chapter 16. A lemma of the proof of
P:tt-many, not a statement.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open scoped Classical in
/-- `fail j` is the failure at the radius j, x the original clocks and y the fresh ones.
If a fraction above ε/40 of the radii fails only with probability δ, then a fraction above
ε/2 has conditional failure above 1/10 only with probability 40 δ/ε: there the mean
fraction exceeds ε/20, and a fraction is at most one. -/
def RareRadiiSupply.{u,w} : Prop :=
  ∀ (Ω : Type u) (Ω' : Type w) [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω)
    (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : Finset ℕ)
    (fail : ℕ → Set (Ω × Ω')) (ε : ℝ) (δ : ℝ≥0∞), 0 < ε →
    (∀ j ∈ D, MeasurableSet (fail j)) →
    (μ.prod ν) {w | ε/40 * (D.card : ℝ) < ((D.filter fun j => w ∈ fail j).card : ℝ)} ≤ δ →
    μ {x | ε/2 * (D.card : ℝ) <
      ((D.filter fun j => 1/10 < ν.real {y | (x,y) ∈ fail j}).card : ℝ)} ≤
        ENNReal.ofReal (40/ε) * δ

end TetrominoDeposition.Exchange
