/-
Le Chen. Measurable versions of the continuum certificate events. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Ordinary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Cell (AxisZ)

/-- A measurable event with the prescribed truth value on every
pair of regular marked streams. The raw predicate may quantify
over all real times. -/
def Reads (E : AxisZ → Prop) (A : Set AxisZ) : Prop :=
  MeasurableSet A ∧ ∀ X, RegularAxis X → (X ∈ A ↔ E X)

def ReadsPair (E : Cell.Copies → Prop) (A : Set Cell.Copies) : Prop :=
  MeasurableSet A ∧ ∀ X, RegularAxis X.1 → RegularAxis X.2 → (X ∈ A ↔ E X)

/-- A deterministic band. Use all layers from the first face through
the second, also for two copies with different launch times. -/
def Crossing (v a b d : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none (before a) (after b) ∧ p.cost v ≤ d

def siteWindow (y r : ℝ) : Set ℤ :=
  {i | |(i : ℝ) - y| ≤ r}

end TetrominoDeposition.Shells
