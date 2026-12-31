/-
Le Chen. T:line-variance. An insertion specified by its occurrence in the ordinary word,
before locating the time slice. Book, Chapter 13. Statement only.
-/
module

public import TetrominoDeposition.LineVariance.SelectedGain.TransferTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.SelectedGain

open Graphical EveryJar

/-- Rank at a single anchor, counted from zero in backward order. -/
def rankAt (a : ℤ) (U : List JarLetter) : ℕ :=
  (U.filter fun z => z.1 == a).length

/-- The mark is included even when several letters at that site have
the same mark. The rank distinguishes the occurrences. -/
structure Occurrence where
  z : JarLetter
  rank : ℕ
  wait : Bool

/-- An admissible insertion at this occurrence. R bounds the absolute
anchor. The split for a wait includes the distinguished letter on the left.
The first extra mark in the waiting case is arbitrary. -/
def usable (d p : ℤ) (R : ℝ) (X : List JarLetter) (o : Occurrence) : Prop :=
  |(o.z.1 : ℝ)| ≤ R ∧ (o.wait = true → o.z.2.2 = true) ∧
  ∃ U V : List JarLetter, X = U ++ o.z :: V ∧ rankAt o.z.1 U = o.rank ∧
    let P := if o.wait then U ++ [o.z] else U
    let Q := if o.wait then V else o.z :: V
    nearCut o.z.1 (P.foldl back (jarStart d p, 0)).2 ∧
      ∀ e : Mark,
        let E := if o.wait then [e, o.z.2] else [o.z.2]
        improves d p (P.map ordinary ++ E.map (fun g => (none, g)) ++ Q.map ordinary)

/-- A single choice on ordinary words, invariant even under distant
exchanges across what will later be slice boundaries. The choice returns
a usable occurrence whenever one exists. -/
def InvariantChoice : Prop :=
  ∀ (d p : ℤ) (R : ℝ), ∃ pick : List JarLetter → Option Occurrence,
    (∀ X Y, reorder X Y → pick X = pick Y) ∧
    (∀ X o, pick X = some o → usable d p R X o) ∧
    ∀ X, (∃ o, usable d p R X o) → ∃ o, pick X = some o

/-- Transport at a two-letter slice handles an exchange involving
the chosen occurrence. C11a controls the cut at the new split. -/
def ChoiceFromTransfer : Prop :=
  LocalLetters → WordTransfer → InvariantChoice

end TetrominoDeposition.LineVariance.SelectedGain
