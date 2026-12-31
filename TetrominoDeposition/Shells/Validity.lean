/-
Le Chen. Path validity, restriction and concatenation at any specified layer. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.History

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Cell (AxisZ)

namespace History

variable (p : History)

/-- Both inclusions matter. No recorded action is spurious and no
launch at the occupied site can be skipped, even for a stay. -/
def Valid (X : AxisZ) (o : ZeroOption) : Prop :=
  IsLayer o p.first ∧ IsLayer o p.last ∧ p.first ≤ p.last ∧
  p.steps.Pairwise (fun d e => d.post < e.post) ∧
  (∀ d ∈ p.steps, d.Allowed ∧ d.post ≤ p.last ∧
    ∃ a, p.first ≤ a ∧ Required X o (p.site a) a d.post d.tag) ∧
  ∀ a b z, p.first ≤ a → b ≤ p.last → Required X o (p.site a) a b z →
    ∃ d ∈ p.steps, d.post = b ∧ d.tag = z

def Across (X : AxisZ) (o : ZeroOption) (a b : Layer) : Prop :=
  p.Valid X o ∧ p.first = a ∧ p.last = b

def Within (a b : Layer) : Prop := p.first ≤ a ∧ a ≤ b ∧ b ≤ p.last

/-- The starting layer is excluded from the list of completed steps. -/
def restrict (a b : Layer) : History :=
  ⟨a, b, p.site a, p.steps.filter (fun d => decide (a < d.post ∧ d.post ≤ b))⟩

def join (q : History) : History :=
  ⟨p.first, q.last, p.start, p.steps ++ q.steps⟩

end History

end TetrominoDeposition.Shells
