/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ChangeDetectionTarget
public import TetrominoDeposition.Cell.WindowSpacingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

/-- Both ordinary maxima on the entire list with terminal tilt u. -/
def priceRange (y : ℤ) (u b : ℝ) (W : List Launch) : Prop :=
  let H := suffixHeight u W
  let x := H 0
  let r := H y - u*y + b
  0 ≤ u ∧ x ≤ r ∧ r < x+1 ∧ (x = r → u = 0)

/-- The turn occurs in the middle list and lies in a separated part
with at most m ordinary launches. The chosen part may depend on
the entire ordinary word. -/
def shortTurn (y : ℤ) (u : ℝ) (m : ℕ) (U V W : List Launch) : Prop :=
  ∃ A z D, keepOrdinary V = A ++ z::D ∧
    turns y u (keepOrdinary U ++ A) z (D ++ keepOrdinary W) ∧
    ∃ p : ℤ → Bool, p z.1 = true ∧ separatedRows p (keepOrdinary V) ∧
      (rows p (keepOrdinary V)).length ≤ m

def roomGain (y : ℤ) (u b : ℝ) (W : List Launch) : Prop :=
  suffixHeight u W 0 + 1 ≤ priced (y+1) u b (lineWord (runPair y u b) W)

end Competition

open Competition

/-- For a prescribed time window pay for two events at a launch
selected from the whole ordinary word. The successful event retains
the turn in this window. Assignment uses the line vacancy rule. -/
def WindowGain.{v} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (s t T : Time), s ≤ t → t ≤ T →
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B →
    ∀ (y : ℤ), 1 ≤ y → ∀ (u b : ℝ) (m : ℕ),
    let R := fun a b ω => (windowWord d L (N ω) (B ω) a b).map (decode d)
    let X := fun ω => R t T ω ++ R s t ω ++ R 0 s ω
    let E := {ω | priceRange y u b (X ω) ∧ shortTurn y u m (R t T ω) (R s t ω) (R 0 s ω)}
    let G := {ω | roomGain y u b (X ω)}
    MeasurableSet E ∧ MeasurableSet G ∧
      pairFactor α (t-s) m * P.real E ≤ P.real (E ∩ G)

end TetrominoDeposition.Cell
