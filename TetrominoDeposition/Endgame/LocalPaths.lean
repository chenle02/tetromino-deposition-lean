/-
Le Chen. Physical paths and restrictions in the variance argument. Book, Chapter 16. One-cell
offsets are from the site itself.
-/
module

public import TetrominoDeposition.Cell.PassageTarget
public import TetrominoDeposition.Cell.FlatTarget
public import TetrominoDeposition.Graphical.Reader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

abbrev Trail := List ℤ × ℤ × ℤ

inductive Cut
  | start
  | path

def distance (x y : ℤ) : ℝ := |(x : ℝ) - y|

/-- The path is read back from y. Empty and complete prefixes count. -/
def Within (k : Cut) (y : ℤ) (r : ℝ) (p : Trail) : Prop :=
  match k with
  | .start => distance p.2.1 y ≤ r
  | .path => ∀ a b : List ℤ, p.1 = a ++ b → distance (y + a.sum) y ≤ r

def offer (X : Profile ℝ) (p : Trail) : ℝ := X p.2.1 + (p.2.2 : ℝ)

def height (n : Counts) (b : Bits) (s : Time) (y : ℤ) (X : Profile ℝ) : ℝ :=
  flow realStep n (marks b) 0 X s y

def limited (k : Cut) (y : ℤ) (r : ℝ) (n : Counts) (b : Bits) (s : Time)
    (X : Profile ℝ) : ℝ :=
  sSup (offer X '' {p ∈ routes n (marks b) 0 s y | Within k y r p})

/-- A tie across the boundary is an exit even if the restricted value is unchanged. -/
def missed (k : Cut) (y : ℤ) (r : ℝ) (n : Counts) (b : Bits) (s : Time)
    (X : Profile ℝ) : Prop :=
  ∃ p ∈ routes n (marks b) 0 s y, offer X p = height n b s y X ∧ ¬ Within k y r p

structure LocalData (Ω : Type*) where
  N : Ω → Counts
  A : Ω → Bits
  v : ℝ
  B : ℕ → ℝ

namespace LocalData

variable {Ω : Type*} (D : LocalData Ω)

def width (t : ℕ) := (D.B t) ^ 2

def gain (s : Time) (y : ℤ) (w : Ω × Profile ℝ) : ℝ :=
  height (D.N w.1) (D.A w.1) s y w.2 - (s : ℝ) * D.v - w.2 y

def loss (k : Cut) (s : Time) (y : ℤ) (r : ℝ) (w : Ω × Profile ℝ) : ℝ :=
  height (D.N w.1) (D.A w.1) s y w.2 -
    limited k y r (D.N w.1) (D.A w.1) s w.2

def exits (k : Cut) (s : Time) (y : ℤ) (r : ℝ) : Set (Ω × Profile ℝ) :=
  {w | missed k y r (D.N w.1) (D.A w.1) s w.2}

end LocalData

end TetrominoDeposition.Endgame
