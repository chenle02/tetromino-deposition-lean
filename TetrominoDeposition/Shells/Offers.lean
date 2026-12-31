/-
Le Chen. Finite lists, whole-pair prices and separate face rewards. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Cost
public import TetrominoDeposition.Ordered.FamilyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical

/-- The relation retains every available price, including repeats
at the same site with different values. -/
abbrev Price := ℤ → ℤ → ℝ → Prop

def SplitPrice (initial : ℤ → ℝ → Prop) (terminal : ℤ → WithBot ℝ) : Price :=
  fun i y r => ∃ s t : ℝ, initial i s ∧ terminal y = ↑t ∧ r = s + t

def Free {m : ℕ} (site : Fin m → ℤ) (offer : Fin m → ℝ) : Price :=
  SplitPrice (fun i s => ∃ k, site k = i ∧ offer k = s) (fun _ => ↑(0 : ℝ))

def Pairs {m : ℕ} (ends : Fin m → ℤ × ℤ) (offer : Fin m → ℝ) : Price :=
  fun i y r => ∃ k, ends k = (i, y) ∧ offer k = r

def Faces (initial terminal : ℤ → WithBot ℝ) : Price :=
  SplitPrice (fun i s => initial i = ↑s) terminal

/-- The line writer's list and the paired singleton. -/
def OrderedPrices (f : Ordered.Offers) : Price × Price :=
  (Free f.site f.offer, Free (m := 1) (fun _ => f.j) (fun _ => 0))

end TetrominoDeposition.Shells
