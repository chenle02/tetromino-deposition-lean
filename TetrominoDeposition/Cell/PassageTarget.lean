/-
Le Chen. Passage weights on the line and the flow for real heights. Book, Chapters 4 and 16.
For the scope of the cut and the direction of time.
-/
module

public import TetrominoDeposition.Graphical.Target
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Algebra.Order.Monoid.WithTop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Physical input x, physical output y. Predecessors are listed backwards. -/
def weightsAt (n : Counts) (b : Marks) (s t : Time) (x y : ℤ) : Set ℤ :=
  {q | ∃ cs, Route n b s y (Ioc s t) cs x q}

/-- The value at a missing endpoint is minus infinity. -/
def passage (n : Counts) (b : Marks) (s t : Time) (x y : ℤ) : WithBot ℤ := by
  classical
  exact if (weightsAt n b s t x y).Nonempty then ↑(sSup (weightsAt n b s t x y)) else ⊥

/-- No floor or rounding. Only the covered offsets use this rule. -/
def realStep (g : Mark) (j : ℤ) (h : Profile ℝ) : ℝ :=
  sSup ((fun c => h c + (weight g j c : ℝ)) '' (readers g : Set ℤ))

def incomingValues (n : Counts) (b : Marks) (s t : Time) (y : ℤ) (u : ℝ) : Set ℝ :=
  {v | ∃ x q : ℤ, passage n b s t x y = ↑q ∧ v = (q : ℝ) + u * ((x : ℝ) - y)}

/-- A launch at r belongs to (s,r]. Its output is the common site z. -/
def ThroughCut (n : Counts) (b : Marks) (s r t : Time) (x y : ℤ) : Prop :=
  (∀ cs q, Route n b s y (Ioc s t) cs x q ↔
    ∃ z later earlier a d, Route n b r y (Ioc r t) later z d ∧
      Route n b s z (Ioc s r) earlier x a ∧ cs = later ++ earlier ∧ q = a + d) ∧
  IsGreatest (range fun z => passage n b s r x z + passage n b r t z y)
    (passage n b s t x y)

/-- The incoming search, both directions of concatenation and the real flow.
All profiles have a finite real value at each site, with no uniform bound. -/
def PassageComposition : Prop :=
  ∃ U : Flow ℝ, Causal U ∧ ∀ n, good n → ∀ b : Marks,
    Evolves realStep U n b ∧
    ∀ s t : Time, s ≤ t → ∀ y : ℤ,
      {x | passage n b s t x y ≠ ⊥}.Finite ∧
      (0 : WithBot ℤ) ≤ passage n b s t y y ∧
      (∀ x, (passage n b s t x y = ⊥ ↔ weightsAt n b s t x y = ∅) ∧
        (∀ q : ℤ, passage n b s t x y = ↑q ↔ IsGreatest (weightsAt n b s t x y) q) ∧
        (passage n b s s x y = if x = y then 0 else ⊥) ∧
        ∀ r ∈ Icc s t, ThroughCut n b s r t x y) ∧
      (∀ h : Profile ℝ, IsGreatest ((fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) ''
        routes n b s t y) (U n b s h t y)) ∧
      ∀ u : ℝ, IsGreatest (incomingValues n b s t y u)
        (U n b s (fun x => u * x) t y - u * y)

end TetrominoDeposition.Cell
