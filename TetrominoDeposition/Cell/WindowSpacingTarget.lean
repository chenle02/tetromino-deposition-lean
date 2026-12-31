/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FiniteReassignmentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {L : ℕ} [NeZero L]

def markWeight (α : unitInterval) (e : Bool) : ℝ :=
  if e then (α:ℝ) else 1-(α:ℝ)

/-- Mass of a particular ordered list on L labelled sites over time h. -/
def wordMass (α : unitInterval) (h : Time) (w : List (Label L)) : ℝ :=
  Real.exp (-((L:ℝ)*h)) * (h:ℝ)^w.length / w.length.factorial *
    (w.map fun z => markWeight α z.2).prod

/-- Actual marked launches on the interval (s,t] in decreasing forward time.
The sites start at d. All labels including the reserved one are retained. -/
def windowWord (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (B : Bits) (s t : Time) :
    List (Label L) :=
  let C := Ring.sites L (shift d n)
  let K := Ring.total C
  let X := labelStream (Ring.anchor C) (fun z => B (z.1+d,z.2))
  ((List.range (K t - K s)).map fun k => X (K s + k)).reverse

end Competition

open Competition

/-- Factor the mass in a deterministic window, keeping both outside
lists. Includes empty intervals and either degenerate mark law. -/
def WindowWords.{v} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (s t T : Time), s ≤ t → t ≤ T →
    (∀ n : Counts, regular n → ∀ B : Bits,
      let R := windowWord d L n B
      segment d L n B T = R t T ++ R s t ++ R 0 s ∧
      ∀ i : ZMod L, ((R s t).filter fun z => z.1 == i).length =
        n (i.val+d) t - n (i.val+d) s) ∧
    ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
      MarkedClocks α P N B →
      let R := fun a b ω => windowWord d L (N ω) (B ω) a b
      let _ : MeasurableSpace (List (Label L)) := ⊤
      Measurable (R t T) ∧ Measurable (R s t) ∧ Measurable (R 0 s) ∧
      ∀ U V W, P.real {ω | R t T ω = U ∧ R s t ω = V ∧ R 0 s ω = W} =
        wordMass α (T-t) U * wordMass α (t-s) V * wordMass α s W

namespace Competition

variable {L : ℕ}

def withinPart (p : ZMod L → Bool) (V : List (Label L)) := V.filter fun z => p z.1

def outsidePart (p : ZMod L → Bool) (V : List (Label L)) := V.filter fun z => !(p z.1)

def eraseSite [NeZero L] (i : ZMod L) (V : List (Label L)) :=
  V.filter fun z => z.1 != i

/-- Two reserved events in one specified spacing, the second sticky.
The length m counts only ordinary events in the chosen part. -/
def pairFactor (α : unitInterval) (h : Time) (m : ℕ) :=
  Real.exp (-(h:ℝ)) * (h:ℝ)^2 * (α:ℝ) / (((m:ℝ)+1)*((m:ℝ)+2))

end Competition

/-- An exact mass identity, so there is no nonzero conditioning
assumption. Keep the two adjacent time intervals and all outside
labels fixed. Forget the reserved site in the middle window on
the right. On the left exactly two of its events appear in that
window, in the specified gap of the recorded inside list. -/
def SpacingMass.{v} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (s t T : Time), s ≤ t → t ≤ T →
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B →
    ∀ (p : ZMod L → Bool) (i : ZMod L), p i = true →
    ∀ U W A D V : List (Label L),
    (∀ z ∈ A ++ D, p z.1 = true ∧ z.1 ≠ i) →
    (∀ z ∈ V, p z.1 = false) →
    let R := fun a b ω => windowWord d L (N ω) (B ω) a b
    let keep := fun ω => R t T ω = U ∧ R 0 s ω = W ∧ outsidePart p (R s t ω) = V
    let X := fun ω => withinPart p (R s t ω)
    P.real {ω | keep ω ∧ ∃ e : Bool, X ω = A ++ (i,e) :: (i,true) :: D} =
      pairFactor α (t-s) (A.length + D.length) *
        P.real {ω | keep ω ∧ eraseSite i (X ω) = A ++ D}

/-- Exact mass of a prescribed pair in a gap in a recorded component,
derived from the laws of the actual finite line words. -/
def WindowSpacing.{v} : Prop := WindowWords.{v} ∧ SpacingMass.{v}

end TetrominoDeposition.Cell
