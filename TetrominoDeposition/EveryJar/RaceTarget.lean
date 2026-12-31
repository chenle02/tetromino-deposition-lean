/- Le Chen. T:line-variance (c), statement only: the backward search of the jar read on
finite words and on the line, and the image inequality for the moving cut. Book, Chapter 13 (the
search, E:jar-offer, E:jar-max, and Step 2 of L:jar-gap, E:jar-gap). Scores, departures, thresholds
and colours are those of L:jar-cut (C0). The ordinary search with its cut (`jarRead`, `jarNextCut`)
and the reassigned word (`jarAssign`, `jarLineWord`) are in ClockTarget.lean. The height is G0's
`lineHeight`. The single cell versions are Cell/CompetitionTarget.lean and
Cell/WordDualityTarget.lean. -/
module

public import TetrominoDeposition.EveryJar.ClockTarget
public import TetrominoDeposition.LineVariance.LineModelTarget
public import TetrominoDeposition.Cell.WordDualityTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter

namespace TetrominoDeposition.EveryJar

open Graphical

/-- Read a finite word backwards: the first letter is the latest launch. -/
def jarSearch (P : JarBoard) (w : List JarLetter) : JarBoard :=
  w.foldl (fun Q z => jarSpread z.2 Q z.1) P

/-- One search started at the output site y with score v. -/
def jarPoint (y v : ℤ) : JarBoard := fun x => if x = y then (v : WithBot ℤ) else ⊥

/-- The two searches of S:jar-clock-place, from 0 with score 0 and from d with score p. -/
def jarStart (d p : ℤ) : JarBoard := fun x => max (jarPoint 0 0 x) (jarPoint d p x)

/-- The letters of a schedule, each with the mark of its key. -/
def jarLetters (b : Marks) (J : List Key) : List JarLetter :=
  J.map fun z => (z.1, b z)

/-- The two searches on the line at backward time r, as passage weights to time t. -/
def passageBoard (n : Counts) (b : Marks) (r t : Time) (d p : ℤ) : JarBoard := fun x =>
  max (Cell.passage n b r t x 0) (Cell.passage n b r t x d + (p : WithBot ℤ))

/-- The image f_k of an ordinary site at cut k: the right sites move one to the right. -/
def jarImage (k x : ℤ) : ℤ := if k < x then x + 1 else x

/-- **E:jar-gap on words** (Step 2 of L:jar-gap, Chapter 13). Start the ordinary search from 0 and d
with cut zero. After every finite word of launches the ordinary scores are the search of the
ordinary letters, and every ordinary score is at most the score at its image of the enlarged search
from 0 and d + 1 along C8's reassigned word. -/
def RaceImage : Prop :=
  ∀ (d : ℤ), 1 ≤ d → ∀ (p : ℤ) (w : List JarLaunch),
    let s : JarState := (jarStart d p, 0)
    let e := w.foldl jarRead s
    e.1 = jarSearch (jarStart d p) (jarOrdinary w) ∧
      ∀ x : ℤ, e.1 x ≤ jarSearch (jarStart (d + 1) p) (jarLineWord s w) (jarImage e.2 x)

/-- **The search reads the passage weights** (Chapter 13: E:jar-update read backwards). For a good
clock record, every pair of sites and every large enough window of anchors, the word of the launches
in the window in (s,t], read backwards from the output y, gives the passage weight from the input x.
-/
def WordSearch : Prop :=
  ∀ n : Counts, good n → ∀ (b : Marks) (s t : Time), s ≤ t → ∀ x y : ℤ,
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J : List Key, Cell.Competition.schedule n Λ s t J →
      jarSearch (jarPoint y 0) (jarLetters b J) x = Cell.passage n b s t x y

/-- **E:jar-max** (Chapter 13). The largest final score of the two searches on the line is
max(H_t(0), H_t(d) + p), and it is attained. -/
def JarMaximum : Prop :=
  ∀ n : Counts, good n → ∀ (b : Marks) (t : Time) (d p : ℤ),
    IsGreatest (Set.range (passageBoard n b 0 t d p))
      (max ((LineVariance.lineHeight n b t 0 : ℤ) : WithBot ℤ)
        ((LineVariance.lineHeight n b t d : ℤ) + (p : WithBot ℤ)))

/-- **C7 of T:line-variance**: the backward search of the jar and the image inequality for the
moving cut. -/
def JarRace : Prop := RaceImage ∧ WordSearch ∧ JarMaximum

end TetrominoDeposition.EveryJar
