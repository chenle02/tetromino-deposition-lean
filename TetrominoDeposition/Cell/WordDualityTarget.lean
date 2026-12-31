/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.CompetitionTarget
public import TetrominoDeposition.Cell.FlatTarget
public import TetrominoDeposition.Graphical.Marked
public import TetrominoDeposition.Graphical.Reader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

abbrev Letter := ℤ × Bool

/-- Events in decreasing forward time. The index is the site's count
before the event, with counting begun at physical time zero. -/
def schedule (n : Counts) (Λ : Finset ℤ) (s t : Time) (J : List Key) : Prop :=
  (∀ z, z ∈ J ↔ z.1 ∈ Λ ∧ n z.1 s ≤ z.2 ∧ z.2 < n z.1 t) ∧
    J.Pairwise fun z w => stamp n t w < stamp n t z

def letters (B : Bits) (J : List Key) : List Letter :=
  J.map fun z => (z.1,B z)

def columns (n : Counts) (Λ : Finset ℤ) : Counts :=
  fun i => if i ∈ Λ then n i else fun _ => 0

def readRow (z : Letter) (h : Profile ℝ) : Profile ℝ :=
  fun j => if j = z.1 then
    if z.2 then max (h j + 1) (max (h (j-1)) (h (j+1))) else h j + 1
  else h j

def source (y : ℤ) (a : ℝ) : Board :=
  fun j => if j = y then (a : Value) else ⊥

def search (y : ℤ) (a : ℝ) (w : List Letter) : Board :=
  w.foldl (fun Z z => spread Z z.1 z.2) (source y a)

/-- Evaluate a backward board against an arbitrary terminal reward.
The maximum must be attained at a site. -/
def evaluates (Z : Board) (h : Profile ℝ) (v : ℝ) : Prop :=
  IsGreatest (range fun i => Z i + (h i : Value)) (v : Value)

end Competition

open Competition

/-- A finite word reads the complete solution with the other columns
turned off. Every fixed output eventually agrees with the original
line, simultaneously for all initial profiles and marks. -/
def WordDuality : Prop :=
  (∀ (w : List Letter) (y : ℤ) (a : ℝ) (h : Profile ℝ),
    evaluates (search y a w) h (a + w.foldr readRow h y)) ∧
  ∀ n : Counts, good n → ∀ s t : Time, s ≤ t →
    (∀ Λ : Finset ℤ, good (columns n Λ) ∧ (∃! J, Competition.schedule n Λ s t J) ∧
      ∀ J, Competition.schedule n Λ s t J → ∀ B : Bits, ∀ h : Profile ℝ,
        (Competition.letters B J).foldr readRow h = flow realStep (columns n Λ) (marks B) s h t) ∧
    ∀ y : ℤ, ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, Competition.schedule n Λ s t J →
      ∀ (B : Bits) (h : Profile ℝ) (a : ℝ),
        evaluates (search y a (Competition.letters B J)) h (a + flow realStep n (marks B) s h t y)

end TetrominoDeposition.Cell
