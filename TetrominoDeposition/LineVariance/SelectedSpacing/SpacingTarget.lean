/-
Le Chen. T:line-variance, statement only. L:jar-spacing in Chapter 13, with the exact insertion
masses for L:jar-price.
-/
module

public import TetrominoDeposition.Cell.GridGainTarget
public import TetrominoDeposition.Graphical.Marked

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.LineVariance.SelectedSpacing

open Graphical
open Cell.Competition (sliceEnd sliceWidth keyAt)

/-- Number of ordinary letters at a in forward slice (i,i+1] of the
equal partition. The word inside the slice is read backwards. -/
def multiplicity (n : Counts) (T : Time) (i : ℕ) (a : ℤ) : ℕ :=
  n a (sliceEnd T (i+1)) - n a (sliceEnd T i)

/-- The occupied anchors joined to a by steps of at most 20.
Only occupied a are queried. -/
def component (n : Counts) (T : Time) (i : ℕ) (a : ℤ) : Set ℤ :=
  {b | Relation.ReflTransGen (fun x y : ℤ =>
    0 < multiplicity n T i x ∧ 0 < multiplicity n T i y ∧ |x-y| ≤ 20) a b}

/-- One event for the ordinary clocks. The chain test allows every
predecessor choice. Components everywhere are finite. For any component
meeting the enlarged box the sum counts all its launches, including
those outside the box and repeated launches at the same anchor. -/
def goodLists (n : Counts) (T : Time) (m : ℕ) : Prop :=
  (∀ y : ℤ, 0 ≤ y → (y : ℝ) ≤ T →
    ¬ chain n 0 (⌊100 * (T : ℝ)⌋₊ + 1) y (Ioc 0 T)) ∧
  ∀ i : ℕ, i < ⌈(T : ℝ)⌉₊ → ∀ a : ℤ, 0 < multiplicity n T i a →
    ∃ F : Finset ℤ, (F : Set ℤ) = component n T i a ∧
      (|(a : ℝ)| ≤ 402 * (T : ℝ) + 8 → (∑ x ∈ F, multiplicity n T i x) ≤ m)

/-- Data read from the lists alone. Counts and the order of nearby
launch keys suffice. Across slices the order follows from the slice
indices, and inside one slice such launches are in the same component.
There is no comparison of numerical times across the two records. -/
def sameRecord (n n' : Counts) (T : Time) : Prop :=
  (∀ a, n a T = n' a T) ∧
  (∀ i : ℕ, i < ⌈(T : ℝ)⌉₊ → ∀ a, multiplicity n T i a = multiplicity n' T i a) ∧
  ∀ p q : Key, p.2 < n p.1 T → q.2 < n q.1 T → |p.1 - q.1| ≤ 20 →
    (stamp n T p < stamp n T q ↔ stamp n' T p < stamp n' T q)

/-- L:jar-spacing, M = 2. The same deterministic size budget and
exceptional event work for all prices, distances, marks and choices. -/
def ListControl.{u} : Prop :=
  (∀ (n n' : Counts), regular n → regular n' → ∀ T : Time, 2 ≤ T → sameRecord n n' T →
    ∀ m : ℕ, goodLists n T m ↔ goodLists n' T m) ∧
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ T : Time, 2 ≤ T →
    (1 / 2 : ℝ) ≤ (sliceWidth T : ℝ) ∧ sliceWidth T ≤ 1 ∧
    ∃ m : ℕ, (m : ℝ) ≤ D * Real.log (2 + (T : ℝ)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
          NullMeasurableSet {ω | goodLists (N ω) T m} P ∧
          P.real {ω | ¬ goodLists (N ω) T m} ≤ C / (T : ℝ) ^ 2

/-- Actual marked launches on the line segment starting at d with L
sites, in decreasing time order on (s,t]. A rank reads the next mark
of its own site, with the index counted from time zero. -/
def windowWord (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (B : Marks) (s t : Time) :
    List (Ring.Letter L) :=
  let C := Ring.sites L (shift d n)
  let K := Ring.total C
  let A := Ring.anchor C
  let X := fun k => (A k, B ((keyAt A k).1 + d, (keyAt A k).2))
  ((List.range (K t - K s)).map fun k => X (K s + k)).reverse

/-- Exactly one reserved letter in the block with prescribed mark g. -/
def oneFactor (μ : Measure Mark) (h : Time) (m : ℕ) (g : Mark) : ℝ :=
  Real.exp (-(h : ℝ)) * (h : ℝ) * μ.real {g} / ((m : ℝ) + 1)

/-- Exactly two reserved letters in the block. Only the second mark in
backward order is prescribed. -/
def twoFactor (μ : Measure Mark) (h : Time) (m : ℕ) (g : Mark) : ℝ :=
  Real.exp (-(h : ℝ)) * (h : ℝ) ^ 2 * μ.real {g} / (((m : ℝ) + 1) * ((m : ℝ) + 2))

/-- Count labels, and retain measurable words for all three time windows. -/
def WindowRecords.{u} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (s t T : Time), s ≤ t → t ≤ T →
    (∀ n : Counts, regular n → ∀ B : Marks,
      let R := windowWord d L n B
      R 0 T = R t T ++ R s t ++ R 0 s ∧
      ∀ i : ZMod L, ((R s t).filter fun z => z.1 == i).length =
        n (i.val+d) t - n (i.val+d) s) ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Marks),
      Inputs μ P N B →
      let _ : MeasurableSpace (List (Ring.Letter L)) := ⊤
      Measurable (fun ω => windowWord d L (N ω) (B ω) s t)

/-- Fix all outside information in a finite box. The mask p includes
the reserved clock i and the desired ordinary sites. Split the inside
ordinary list as A ++ D at any gap, including either end. The first
event is a departure, the second a wait. No division by a record mass. -/
def ExtraMass.{u} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (s t T : Time), s ≤ t → t ≤ T →
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Marks),
    Inputs μ P N B →
    ∀ (p : ZMod L → Bool) (i : ZMod L), p i = true →
    ∀ (U W A D V : List (Ring.Letter L)) (g : Mark),
    (∀ z ∈ A ++ D, p z.1 = true ∧ z.1 ≠ i) →
    (∀ z ∈ V, p z.1 = false) →
    let R := fun a b ω => windowWord d L (N ω) (B ω) a b
    let keep := fun ω => R t T ω = U ∧ R 0 s ω = W ∧
      ((R s t ω).filter fun z => !(p z.1)) = V
    let X := fun ω => (R s t ω).filter fun z => p z.1
    let mass := P.real {ω | keep ω ∧ ((X ω).filter fun z => z.1 != i) = A ++ D}
    let m := A.length + D.length
    P.real {ω | keep ω ∧ X ω = A ++ (i,g) :: D} = oneFactor μ (t-s) m g * mass ∧
    P.real {ω | keep ω ∧ ∃ e : Mark, X ω = A ++ (i,e) :: (i,g) :: D} =
      twoFactor μ (t-s) m g * mass

/-- C12. The deterministic selection and gain are separate units. -/
def JarSpacing.{u} : Prop := ListControl.{u} ∧ WindowRecords.{u} ∧ ExtraMass.{u}

end TetrominoDeposition.LineVariance.SelectedSpacing
