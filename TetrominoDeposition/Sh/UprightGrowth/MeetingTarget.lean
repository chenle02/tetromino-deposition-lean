/-
Le Chen. I1, L1–L2 to L6–L7. Book, Chapter 20. Based on Sh/AnchorMeetingTarget. Internal
proof interface.
-/
module

public import TetrominoDeposition.Sh.UprightGrowthTarget
public import TetrominoDeposition.Cell.MeetingTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell Cell.Retention

universe u

/-- Compare the three offers including their offsets, with ties to the left. -/
def barChoice (v : Profile ℝ) : ℤ :=
  if v 0 + 1 ≤ v (-1) + 3/4 ∧ v 1 ≤ v (-1) then -1
  else if v 1 + 3/4 ≤ v 0 + 1 then 0 else 1

def barOffset (u : ℝ) (s : Time) (n : Counts) (i : ℤ) : ℤ :=
  barChoice (fun c => leftLim (fun t => xi (3/4) n t u (i + c)) s)

def barParents (u : ℝ) (T : Time) (n : Counts) : Parents :=
  fun z => barOffset u (stamp n T z) n z.1

def barAncestor (u : ℝ) (r T : Time) (n : Counts) (y : ℤ) : ℤ :=
  (selected n (barParents u T n) (Ioc r T) y).2.1

/-- L1. The selected input attains the value with its actual payment.
Only the starting site and existence of an optimal word are needed. -/
def BarOptimal : Prop :=
  ∀ n : Counts, good n → ∀ (u : ℝ) (t : Time) (y : ℤ),
    let x := barAncestor u 0 t n y
    ∃ cs q, moves (3/4) n full 0 y (Ioc 0 t) cs x q ∧
      xi (3/4) n t u y = u * x + q

def BarReader : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
    ∀ (u : ℝ) (t : Time), AEMeasurable (barAncestor u 0 t ∘ N) P

/-- L2. One constant, all slopes, with the mean absolute deviation of
the normalized upright field at the same age and slope. -/
def BarMeeting : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
    ∀ t : Time, 2 ≤ t → ∀ (u : ℝ) (j : ℕ), 1 ≤ j →
      (j : ℝ) ≤ c₁ * t / (1 + mad P N t u) ^ 2 →
      3/4 ≤ P.real {ω | barAncestor u 0 t (N ω) 0 = barAncestor u 0 t (N ω) j}

end TetrominoDeposition.Sh.Upright.Growth
