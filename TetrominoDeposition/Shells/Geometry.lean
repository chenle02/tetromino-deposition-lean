/-
Le Chen. Layerwise comparisons and confinement of paths. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Validity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical

namespace History

variable (p q : History)

def On (o : ZeroOption) (c : Layer) : Prop :=
  IsLayer o c ∧ c ∈ Icc p.first p.last

def Confined (o : ZeroOption) (J : Set ℤ) : Prop :=
  ∀ c, p.On o c → p.site c ∈ J

def MeetsAt (o : ZeroOption) (c : Layer) : Prop :=
  p.On o c ∧ q.On o c ∧ p.site c = q.site c

def Apart (o : ZeroOption) : Prop :=
  ∀ c, ¬ p.MeetsAt q o c

/-- Compare at every common layer, even when only the other copy rings. -/
def Close (o : ZeroOption) (width : ℝ) : Prop :=
  ∀ c, p.On o c → q.On o c → |(p.site c : ℝ) - q.site c| ≤ width

/-- This permits coincident positions away from a shared decision. -/
def SeparateUses : Prop :=
  ∀ t z, p.Uses t z → ¬ q.Uses t z

end History

end TetrominoDeposition.Shells
