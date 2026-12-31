/-
Le Chen. T:line-variance. Transport a prescribed insertion through interleavings of
ordinary components. Book, Chapter 13. Statement only.
-/
module

public import TetrominoDeposition.LineVariance.SelectedGain.LocalTarget
public import TetrominoDeposition.EveryJar.HingeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.SelectedGain

open Graphical EveryJar

/-- One adjacent exchange, anywhere in an ordinary word. -/
def exchange (X Y : List JarLetter) : Prop :=
  ∃ (U V : List JarLetter) (z w : JarLetter), 20 < |z.1 - w.1| ∧
    X = U ++ z :: w :: V ∧ Y = U ++ w :: z :: V

/-- The order may vary only by exchanges of distant letters. -/
def reorder := Relation.EqvGen exchange

/-- The mask selects whole components of the ordinary word. -/
def separated (f : ℤ → Bool) (X : List JarLetter) : Prop :=
  ∀ z ∈ X, ∀ w ∈ X, f z.1 = true → f w.1 = false → 20 < |z.1 - w.1|

def inside (f : ℤ → Bool) (X : List JarLetter) : List JarLetter :=
  X.filter fun z => f z.1

def outside (f : ℤ → Bool) (X : List JarLetter) : List JarLetter :=
  X.filter fun z => !(f z.1)

/-- Keep all extra launches and the selected ordinary component. -/
def marked (f : ℤ → Bool) (Y : List JarLaunch) : List JarLaunch :=
  Y.filter fun z => z.1.elim true f

/-- The gain is measured before any clipping to a box. -/
def improves (d p : ℤ) (Y : List JarLaunch) : Prop :=
  jarTop d p (jarOrdinary Y) + 1 ≤ jarTop (d+1) p (jarLineWord (jarStart d p, 0) Y)

/-- Exchange and transport for the selected component. All words are in
backward order. U and W lie outside the chosen slice, L and R are its
ordinary letters on either side of a prescribed block of extra marks E. -/
structure WordTransfer : Prop where
  partition : ∀ f X, separated f X → reorder X (inside f X ++ outside f X)
  transfer : ∀ (d p a : ℤ) (f : ℤ → Bool) (U L R W : List JarLetter)
      (E : List Mark) (U' Y W' : List JarLaunch),
    (∃ g : Mark, (a,g) ∈ inside f (L ++ R)) →
    separated f (L ++ R) →
    nearCut a ((U ++ L).foldl back (jarStart d p, 0)).2 →
    improves d p ((U ++ L).map ordinary ++ E.map (fun g => (none, g)) ++
      (R ++ W).map ordinary) →
    reorder U (jarOrdinary U') → reorder W (jarOrdinary W') →
    reorder (outside f (L ++ R)) (outside f (jarOrdinary Y)) →
    marked f Y = (inside f L).map ordinary ++ E.map (fun g => (none, g)) ++
      (inside f R).map ordinary →
    improves d p (U' ++ Y ++ W')

/-- LocalLetters is C11a. C0 supplies the threshold range and width
bound, and C9 identifies the maximum on a word. -/
def TransferFromLocal : Prop :=
  LocalLetters → JarOffsets → CutChoice → JarWordGain → WordTransfer

end TetrominoDeposition.LineVariance.SelectedGain
