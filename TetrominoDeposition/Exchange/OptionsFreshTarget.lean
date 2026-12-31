/-
Le Chen. The part without a model. From few failures over all clocks to few
radii at which the failure is likely under the fresh clocks alone. Book, Chapter 16. A lemma
of the proof of P:tt-many, not a statement.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Exchange

open scoped Classical in
/-- E j is the failure at the index j, a set of pairs (original clocks, fresh clocks).
Index j is bad for a when the fresh clocks fail with probability above p. If more than a
fraction η of the indices is bad, the mean fraction of failures exceeds p*η, so the fraction
exceeds p*η/2 with probability at least p*η/2 under the fresh clocks. -/
def FreshCountSupply.{u,v} : Prop :=
  ∀ (A : Type u) (B : Type v) [MeasurableSpace A] [MeasurableSpace B]
    (θ : Measure A) (ν : Measure B) [IsProbabilityMeasure θ] [IsProbabilityMeasure ν]
    (R : Finset ℕ) (E : ℕ → Set (A × B)), (∀ j, MeasurableSet (E j)) →
    ∀ p η : ℝ, 0 < p → 0 < η →
      θ.real {a | η * (R.card : ℝ) <
        ((R.filter fun j => p < ν.real {b | (a,b) ∈ E j}).card : ℝ)} ≤
      2/(p*η) * (θ.prod ν).real {z | p*η/2 * (R.card : ℝ) <
        ((R.filter fun j => z ∈ E j).card : ℝ)}

end TetrominoDeposition.Exchange
