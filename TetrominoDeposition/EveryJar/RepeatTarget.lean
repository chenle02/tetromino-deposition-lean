/-
Le Chen. T:line-variance (c). Repeating a letter at its own anchor in the preceding open
gap. Book, Chapter 13 (L:jar-repeat). Statement only.
-/
module

public import TetrominoDeposition.EveryJar.RewardTarget
public import TetrominoDeposition.EveryJar.StoppedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

/-- A decision is a launch key and its chosen reader offset, as in C1.
The next decision back in time is on that input. An empty tail goes to zero. -/
def jarGapStart (O : JarHistory) (t : Time) : List (Key × ℤ) → Time
  | [] => 0
  | (p, _) :: _ => stamp O.1 t p

/-- The initial wait from t to the first decision has no assigned letter. -/
def jarGaps (O : JarHistory) (t : Time) : List (Key × ℤ) → List (Set Time)
  | [] => []
  | (p, _) :: l => Ioo (jarGapStart O t l) (stamp O.1 t p) :: jarGaps O t l

/-- D is the rejected stream, E its extra bits in rejected-stream order.
Take only proposals at the ordinary anchor, with the full ordinary mark
and extra bit true, strictly between the two ordinary decision times. -/
def jarMatchesAt (O D : JarHistory) (E : Bits) (t : Time) (p : Key)
    (l : List (Key × ℤ)) : Finset ℕ :=
  (Finset.range (D.1 p.1 t)).filter fun j =>
    stamp D.1 t (p.1, j) ∈ Ioo (jarGapStart O t l) (stamp O.1 t p) ∧
      D.2 (p.1, j) = O.2 p ∧ E (p.1, j) = true

/-- Sum all matches, including repeated occurrences of one anchor.
The count is taken before imposing any stop or eligibility test. -/
def jarRepeats (O D : JarHistory) (E : Bits) (t : Time) : List (Key × ℤ) → ℕ
  | [] => 0
  | (p, _) :: l => (jarMatchesAt O D E t p l).card + jarRepeats O D E t l

/-- Measurability for each fixed list and disjointness for the actual
selected trace. C1 supplies a measurable reader of that countable list. -/
def JarRepeatReaders : Prop :=
  ∀ t : Time,
    (∀ l, Measurable fun p : (JarHistory × JarHistory) × Bits =>
      jarRepeats p.1.1 p.1.2 p.2 t l) ∧
    ∀ O : JarHistory, good O.1 → ∀ y : ℤ,
      (jarGaps O t (jarSelected O.1 O.2 true t y).1).Pairwise Disjoint

/-- Comparison survives a stop. Both before and through the upper time,
ordinary marked sites and every site of strict gain are marked in A. -/
def JarMarkedInclusion (O A : JarHistory) (t : Time) (y : ℤ) : Prop :=
  ∀ f : Bool,
    let h := jarValue O.1 O.2 f t y
    let H := jarValue A.1 A.2 f t y
    h ≤ H ∧ (jarAncestor O.1 O.2 f t y = 0 ∨ h < H → jarAncestor A.1 A.2 f t y = 0)

/-- Every matched proposal is used by the accelerated history. The gain
is at least their count. The original step may have negative weight. -/
def JarRepeatGain (O D : JarHistory) (E : Bits) (A : JarHistory) (t : Time) (y : ℤ) : Prop :=
  let l := (jarSelected O.1 O.2 true t y).1
  (∀ pre p c tail, l = pre ++ (p, c) :: tail → ∀ j ∈ jarMatchesAt O D E t p tail,
    fires A.1 A.2 p.1 (stamp D.1 t (p.1, j)) (O.2 p)) ∧
  jarValue O.1 O.2 true t y + jarRepeats O D E t l ≤ jarValue A.1 A.2 true t y

/-- In a finite experiment only the anchors of the selected decisions
must be in the box. The histories outside the box keep the ordinary bits. -/
def JarRepeatBox : Prop :=
  ∀ (Λ : Finset ℤ) (T : Time) (X : JarHistory), good X.1 →
    ∀ (δ : unitInterval) (x : TrialField),
      let J := readBox Λ 0 T X.1
      let ((O,D),E) := jarProposal X x
      let A := jarMasked X (jarChanged δ T X J x) true
      ∀ t : Time, t ≤ T → ∀ y : ℤ,
        JarMarkedInclusion O A t y ∧
        (jarStopped δ T X J x = false → jarAncestor O.1 O.2 true t y = 0 →
          (∀ z ∈ (jarSelected O.1 O.2 true t y).1, z.1.1 ∈ Λ) →
          JarRepeatGain O D E A t y)

/-- On the line one event of full probability in the counts serves
all horizons, marks, parameters, bits, observation times and sites. -/
def JarRepeatLine.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    ∀ᵐ ω ∂P, ∀ (T : Time) (b : Marks) (δ : unitInterval) (x : TrialField),
      let X := (N ω, b)
      let ((O,D),E) := jarProposal X x
      let A := jarAccelerated δ T X x
      ∀ t : Time, t ≤ T → ∀ y : ℤ,
        JarMarkedInclusion O A t y ∧
        (jarLineStopped δ T X x = false → jarAncestor O.1 O.2 true t y = 0 →
          JarRepeatGain O D E A t y)

/-- C4. The probability of few matches belongs to C6. -/
def JarRepeats.{u} : Prop := JarRepeatReaders ∧ JarRepeatBox ∧ JarRepeatLine.{u}

/-- The deterministic rules and C3's removal of the box suffice. -/
def JarRepeatsSupply.{u} : Prop :=
  JarReward → JarParentRule → JarParentPaths → JarSplit → JarDecisions →
    JarBoxRemoval.{u} → JarRepeats.{u}

end TetrominoDeposition.EveryJar
