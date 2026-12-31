/-
Le Chen. A part of the proof. The assignments of a pair of clocks are the coupled systems
that P:tt-lines asks for. This file has the statement only. Book, Chapter 16: strips 1
and 4 use one change for each k, strips 2 and 3 one for each l, tested in both exteriors.
-/
module

public import TetrominoDeposition.Exchange.MatchTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables Shells.Lines
open Graphical (Counts)

/-- One pair Z of measurable versions serves all k and l: Z X k l is the assignment (k,l) for
almost every X. Inside the time distance r and the sites |x| ≤ D W_r both assignments with
the interior l have the clocks of l, so they are coupled on every strip there. A single
copy is coupled on every strip. -/
def CoupledAssignments.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
    let μ := (P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))
    ∀ (S : Scales) (r D : ℝ), 0 < r → 0 ≤ D * S.W r →
    ∀ (θ : Measure Clock) [IsProbabilityMeasure θ], θ.map Subtype.val = μ →
      (∀ (lo hi x : ℝ), lo < hi → 0 ≤ x →
        Coupled (θ.map fun X (_ : Unit) => X) μ ⟨lo,hi,siteWindow 0 x⟩) ∧
      ∃ Z : Clock × Clock → Bool → Bool → Clock,
        (∀ k l, Measurable fun X => Z X k l) ∧
        (∀ᵐ X ∂θ.prod θ, ∀ k l, (Z X k l).1 = assigned S r D (values X) k l) ∧
        ∀ (l : Bool) (lo hi x : ℝ), -r ≤ lo → lo < hi → hi ≤ r → 0 ≤ x → x ≤ D * S.W r →
          Coupled ((θ.prod θ).map fun X k => Z X k l) μ ⟨lo,hi,siteWindow 0 x⟩

end TetrominoDeposition.Exchange.Match
