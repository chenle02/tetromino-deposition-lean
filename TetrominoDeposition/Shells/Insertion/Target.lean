/-
Le Chen. S6 insertion. Conditional sampling by insertion on the marked line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Collection
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

open Graphical (Counts)

/-- One rule per reference box and conditioning event, fixed before
assigning time translates, sites, levels or subcollections. The law
is that of the original two independent marked halves. -/
def TranslatedInsertion.{u} : Prop :=
  ∃ read : Reader, Extraction read ∧
    ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let g := Cell.stored N B
      let f := Prod.map g g
      let Q := P.map g
      let μ := Q.prod Q
      (∀ b : Band, 0 < b.span → ∀ o : Origin,
        μ.map (read b o) = localLaw μ read b) ∧
      ∃ k : Request → Rule,
        (∀ r, Admissible μ read r → LocalChange μ read r (k r)) ∧
        ∀ (I : Type) [Fintype I] (r : I → Request), (∀ i, Admissible μ read (r i)) →
          FiniteChanges.{u} (P.prod P) f μ read k r

end TetrominoDeposition.Shells.Insertion
