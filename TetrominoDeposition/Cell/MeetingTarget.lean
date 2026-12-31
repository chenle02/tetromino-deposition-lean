/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.ClockApplicationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

def lineValue (u : ℝ) (p : ParentHistory) (t : Time) :=
  flow realStep p.1.1 (marks p.1.2) 0 (initialLine u) t

/-- Ordinary launches on the chosen path, in decreasing time order,
including stays. Each slot records the output and its pre-launch count. -/
def visits (u : ℝ) (p : ParentHistory) : Set Time → ℤ → List Slot → Prop
  | w, y, [] => ∀ v ∈ w, ¬ring p.1.1 y v
  | w, y, z::zs => ∃ v ∈ w, ring p.1.1 y v ∧
      (∀ t ∈ w, ring p.1.1 y t → t ≤ v) ∧ z = slotAt p.1.1 y v ∧
      visits u p (w ∩ Iio v) (y + proposedOffset u v p y (p.1.2 z) (p.2 z)) zs

def lastVisit (p : ParentHistory) (r T : Time) : List Slot → Time
  | [] => r
  | z::_ => stamp p.1.1 T z

/-- In the independent proposal stream D use the *output* of z over
the gap (a,b] on its chosen input. Count successful proposals matching
both type and priority, even for a supported launch. -/
def repeatsAt (O D : ParentHistory) (X : Bits) (z : Slot) (a b : Time) : ℕ :=
  ((Finset.Ico (D.1.1 z.1 a) (D.1.1 z.1 b)).filter fun j =>
    D.1.2 (z.1,j) = O.1.2 z ∧ D.2 (z.1,j) = O.2 z ∧ X (z.1,j) = true).card

def repeats (O D : ParentHistory) (X : Bits) (r T : Time) : List Slot → ℕ
  | [] => 0
  | z::zs => repeatsAt O D X z (lastVisit O r T zs) (stamp O.1.1 T z) +
      repeats O D X r T zs

/-- A measurable list and gain, with simultaneous pointwise agreement
on good histories. The slots refer to the entire ordinary
history from time zero, even if the cut is positive. -/
def RepeatReaders : Prop :=
  ∀ (u : ℝ) (r T : Time), r ≤ T → ∀ y : ℤ,
    ∃ (L : ParentHistory → List Slot) (G : (ParentHistory × ParentHistory) × Bits → ℕ),
      (∀ l, MeasurableSet {p | L p = l}) ∧ Measurable G ∧
      ∀ O : ParentHistory, good O.1.1 →
        (∀ l, visits u O (Ioc r T) y l ↔ L O = l) ∧
        ∀ D : ParentHistory, good D.1.1 → ∀ X, G ((O,D),X) = repeats O D X r T (L O)

/-- A gain of at least one physical unit per matching repeat. The
first two conclusions, including mark inheritance, allow a stop. -/
def RepeatGain : Prop :=
  ∀ (Λ : Finset ℤ) (r T : Time), r ≤ T → ∀ (u : ℝ) (δ : unitInterval)
    (p : ParentHistory), good p.1.1 → ∀ x : TrialField,
    let J := readBox Λ r T p.1.1
    let ((O,D),X) := proposalData p x
    let A := accelerated δ u r T p J x
    ∀ t ∈ Icc r T, ∀ y : ℤ,
      lineValue u O t y ≤ lineValue u A t y ∧
      (ancestor u r t O y = 0 ∨ lineValue u O t y < lineValue u A t y →
        ancestor u r t A y = 0) ∧
      (boxStop δ u r T p J x = 0 → ancestor u r t O y = 0 →
        ∀ l, visits u O (Ioc r t) y l → (∀ z ∈ l, z.1 ∈ Λ) →
          lineValue u O t y + repeats O D X r t l ≤ lineValue u A t y)

def PathRepeats : Prop := RepeatReaders ∧ RepeatGain

/-- A lower bound on the probability of matching both marks.
At α = 1 only sticky launches occur. -/
def matchRate (α : unitInterval) : ℝ :=
  if α = 1 then 1/2 else min (α:ℝ) (1-(α:ℝ)) / 2

def allowedMarks (α β : unitInterval) (O : ParentHistory) : Prop :=
  (α = 1 → ∀ z, O.1.2 z = true) ∧ (β = 0 → ∀ z, O.2 z = false)

/-- Fix the ordinary path first. Proposals and success bits have
their independent laws, without imposing a stop or restricting sites. -/
def RepeatTail.{v} : Prop :=
  ∀ (α β δ : unitInterval), 0 < α → (β = 0 ∨ (β:ℝ) = 1/2) →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B R : Ω → Bits), MarkedClocks α P N B → Priorities β P N B R →
    let D := fun ω => ((N ω,B ω),R ω)
    ∀ (r T : Time), r ≤ T → ∀ (u : ℝ) (O : ParentHistory),
    good O.1.1 → allowedMarks α β O → ∀ y l, visits u O (Ioc r T) y l →
    let k := (T:ℝ) - (r:ℝ)
    k/2 ≤ (lastVisit O r T l : ℝ) - (r:ℝ) →
    ∀ b : ℝ, 0 ≤ b → 16*(1+b) ≤ (δ:ℝ) * matchRate α * k →
      (P.prod (coinLaw δ)).real {z | (repeats O (D z.1) z.2 r T l : ℝ) ≤ b} ≤ 1/4

/-- L:power-meeting in physical units, for either order of ties.
A single constant for the given α works also for every linear start. -/
def FixedMeeting.{v} : Prop :=
  ∀ α : unitInterval, 0 < α → ∃ C : ℝ, 0 < C ∧
  ∀ β : unitInterval, (β = 0 ∨ (β:ℝ) = 1/2) →
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B R : Ω → Bits), MarkedClocks α P N B → Priorities β P N B R →
    let H := fun ω => ((N ω,B ω),R ω)
    ∀ (u : ℝ) (r T : Time),
    let k := (T:ℝ) - (r:ℝ)
    1 ≤ k → ∀ m : ℕ, 1 ≤ m → ∀ a b η : ℝ, 0 ≤ b →
      P.real {ω | lineValue u (H ω) T 0 ∉ Icc a (a+b)} ≤ η →
      P.real {ω | ancestor u r T (H ω) 0 ≠ ancestor u r T (H ω) m} ≤
        C * (η + (m:ℝ)*(1+b)^2/k)

end TetrominoDeposition.Cell
