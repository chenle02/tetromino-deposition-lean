/-
Le Chen. S6 insertion. A finite local list with time, site and mark. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Ordinary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

/-- The box based at zero has open time interior and finite integer offsets.
The two deterministic faces are quiet almost surely at each fixed translate. -/
structure Band where
  span : ℝ
  sites : Finset ℤ

abbrev Origin := ℝ × ℤ
abbrev Point := ℝ × Tag

/-- Standard Borel ambient space. The length specifies the active entries. -/
abbrev Code := ℕ × (ℕ → Point)

def emptyCode : Code := (0,fun _ => (0,0,false))

def Proper (b : Band) (x : Code) : Prop :=
  (∀ i < x.1, (x.2 i).1 ∈ Ioo (0:ℝ) b.span ∧ (x.2 i).2.1 ∈ b.sites) ∧
  (∀ i j, i < j → j < x.1 → (x.2 i).1 < (x.2 j).1) ∧
  ∀ i, x.1 ≤ i → x.2 i = (0,0,false)

def Holds (x : Code) (t : ℝ) (z : Tag) : Prop :=
  ∃ i < x.1, x.2 i = (t,z)

def Extends (x y : Code) : Prop :=
  ∀ t z, Holds x t z → Holds y t z

/-- No collision with old points, including points of the other colour.
On malformed inputs the list of additions is empty. -/
def Fresh (b : Band) (x d : Code) : Prop :=
  Proper b d ∧ (¬ Proper b x → d = emptyCode) ∧
  ∀ t z w, Holds x t z → ¬ Holds d t w

def Merged (b : Band) (x d y : Code) : Prop :=
  Proper b y ∧ y.1 = x.1 + d.1 ∧
    ∀ t z, Holds y t z ↔ Holds x t z ∨ Holds d t z

def Inside (b : Band) (o : Origin) (t : ℝ) (i : ℤ) : Prop :=
  t ∈ Ioo o.1 (o.1+b.span) ∧ i-o.2 ∈ b.sites

def Added (o : Origin) (d : Code) (t : ℝ) (z : Tag) : Prop :=
  Holds d (t-o.1) (z.1-o.2,z.2)

end TetrominoDeposition.Shells.Insertion
