/- Le Chen. I1 L1–L2. Marked decisions at the strict past. Adapted from
Sh/AnchorMeetingTarget. -/
module

public import TetrominoDeposition.Sh.UprightGrowth.MeetingTarget
public import TetrominoDeposition.Sh.PathProof

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell Cell.Retention

universe u

def barDescendants (u : ℝ) (r T : Time) (n : Counts) : Set ℤ :=
  {y | barAncestor u r T n y = 0}

/-- All ordinary decisions, latest first. A slot gives the ringing
output and its pre-ring count, including decisions that stay put. -/
def barVisits (u : ℝ) (n : Counts) : Set Time → ℤ → List Slot → Prop
  | w, y, [] => ∀ v ∈ w, ¬ring n y v
  | w, y, z::zs => ∃ v ∈ w, ring n y v ∧
      (∀ t ∈ w, ring n y t → t ≤ v) ∧ z = slotAt n y v ∧
      barVisits u n (w ∩ Iio v) (y + barOffset u v n y) zs

/-- Only the slot and gap arithmetic of Cell.repeats is used. Both
streams have constant type and priority, so every success matches. -/
def barHistory (n : Counts) : ParentHistory := ((n, full), fun _ => false)

def barRepeats (n d : Counts) (X : Bits) (r T : Time) (l : List Slot) : ℕ :=
  repeats (barHistory n) (barHistory d) X r T l

/-- The input chosen by a hypothetical ring descends from site zero
at r, as tested just before s in the accelerated history. -/
def barEligible (u : ℝ) (r s : Time) (a : Counts) (i : ℤ) : Prop :=
  (selected a (barParents u s a) (Ioo r s) (i + barOffset u s a i)).2.1 = 0

/-- L2. Fix the ordinary list before drawing the proposals and the
independent success bits. The gaps cover at least half the age. -/
def BarRepeatTail : Prop :=
  ∀ (δ : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : Ω → Counts), Clocks P D →
    ∀ (r T : Time), r ≤ T → ∀ (u : ℝ) (n : Counts), good n →
    ∀ y l, barVisits u n (Ioc r T) y l →
      let k := (T : ℝ) - r
      k / 2 ≤ (lastVisit (barHistory n) r T l : ℝ) - r →
      ∀ b : ℝ, 0 ≤ b → 32 * (1 + b) ≤ (δ : ℝ) * k →
        (P.prod (coinLaw δ)).real {z | (barRepeats n (D z.1) z.2 r T l : ℝ) ≤ b} ≤ 1/4

/-- L2. A deterministic real interval at the origin controls the
chance of distinct starting sites. No accelerated law is assumed. -/
def BarFixedMeeting : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
    ∀ t : Time, 2 ≤ t → ∀ (u : ℝ) (j : ℕ), 1 ≤ j →
    ∀ a b η : ℝ, 0 ≤ b → P.real {ω | field N t u 0 ω ∉ Icc a (a+b)} ≤ η →
      P.real {ω | barAncestor u 0 t (N ω) 0 ≠ barAncestor u 0 t (N ω) j} ≤
        C * (η + (j : ℝ) * (1 + b) ^ 2 / t)

/-- L2. The interval centred at the mean has total length K(1+L).
The integrability clause gives the intended meaning to both means. -/
def BarCenteredMiss : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (t : Time) (u : ℝ),
    Integrable (field N t u 0) P ∧
    ∀ K : ℝ, 0 < K →
      let b := K * (1 + mad P N t u)
      let a := mean P N t u - b / 2
      P.real {ω | field N t u 0 ω ∉ Icc a (a+b)} ≤ 2 / K

end TetrominoDeposition.Sh.Upright.Growth
