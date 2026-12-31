/-
Le Chen. T:line-variance, statement only. L:jar-change, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.HingeTarget
public import TetrominoDeposition.LineVariance.SelectedGain.LocalTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.LastChange

open Graphical EveryJar

/-- In backward order a departure needs the change mark alone.
An exterior wait needs any mark followed by the change mark. -/
def extras (wait : Bool) (g e : Mark) : List Mark :=
  if wait then [e, g] else [g]

/-- Split the ordinary word at the insertion gap. The selected letter
is the first of D for a departure or the last of A for a wait.
The support witness is read at the end of the search, so the support
clause of SelectedGain.BoxDetection applies directly. -/
structure Change (d p : ℤ) (W A D : List JarLetter) (z : JarLetter) (wait : Bool) : Prop where
  split : W = A ++ D
  side : if wait then z.2.2 = true ∧ ∃ U, A = U ++ [z] else ∃ V, D = z :: V
  support : ∃ y : ℤ, jarSearch (jarStart d p) W y ≠ ⊥ ∧ |y - z.1| ≤ 4
  cut : SelectedGain.nearCut z.1 (A.foldl SelectedGain.back (jarStart d p, 0)).2
  /-- Insert exactly the prescribed block, with no clipping. C11 transports
  the inequality to interleavings and words with other extra launches. -/
  gain : ∀ e : Mark, jarTop d p W + 1 ≤ jarTop (d+1) p
    (jarLineWord (jarStart d p, 0) (A.map SelectedGain.ordinary ++
      (extras wait z.2 e).map (fun g => (none, g)) ++ D.map SelectedGain.ordinary))

/-- At a common maximizing input, one ordinary split works for every
choice of the free mark. The word is ordered latest first. -/
def WordChange : Prop :=
  ∀ d : ℤ, 1 ≤ d → ∀ (p : ℤ) (W : List JarLetter) (x : ℤ),
    jarSearch (jarPoint 0 0) W x = (jarTop d p W : WithBot ℤ) →
    jarSearch (jarPoint d p) W x = (jarTop d p W : WithBot ℤ) →
    ∃ A D z wait, Change d p W A D z wait

/-- C0 supplies the offsets, rewards and threshold. C8 identifies the
cut after a letter, C7 supplies the image inequality and C9 the maximum. -/
def ChangeFromRules : Prop :=
  JarOffsets → JarReward → CutChoice → JarNextCut → RaceImage → JarWordGain → WordChange

end TetrominoDeposition.LineVariance.LastChange
