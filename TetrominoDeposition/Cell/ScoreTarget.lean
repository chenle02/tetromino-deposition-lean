/-
Le Chen. Scores and the first maximizing endpoint on the line. Book, Chapter 4. No time
reversal of the marked process.
-/
module

public import TetrominoDeposition.Cell.Extent
public import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Physical start and end times, including zero duration. -/
abbrev Window := {w : Time × Time // w.1 ≤ w.2}

/-- The fixed site is z. The opposite site is z+i. -/
def EndFixed.start (side : EndFixed) (z i : ℤ) : ℤ :=
  match side with
  | .output => z+i
  | .input => z

def EndFixed.finish (side : EndFixed) (z i : ℤ) : ℤ :=
  match side with
  | .output => z
  | .input => z+i

/-- Pairs of offset and best signed weight for that offset. -/
def choices (n : Counts) (b : Marks) (z : ℤ) (w : Window) (side : EndFixed) : Set (ℤ × ℤ) :=
  {p | passage n b w.val.1 w.val.2 (side.start z p.1) (side.finish z p.1) = ↑p.2}

def pay (side : EndFixed) (u : ℝ) (p : ℤ × ℤ) : ℝ :=
  p.2 + u * ((side.start 0 p.1 : ℝ) - side.finish 0 p.1)

def lineScore (n : Counts) (b : Marks) (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ) : ℝ :=
  sSup (pay side u '' choices n b z w side)

def winners (n : Counts) (b : Marks) (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ) : Set ℤ :=
  {i | ∃ q : ℤ, (i,q) ∈ choices n b z w side ∧ pay side u (i,q) = lineScore n b z w side u}

abbrev ScoreField := ℤ → Window → EndFixed → ℝ → ℝ × ℤ

/-- Least maximizing offset, equivalently the least opposite site. -/
def scores (n : Counts) (b : Marks) : ScoreField :=
  fun z w side u => (lineScore n b z w side u, sInf (winners n b z w side u))

def PointwiseScores (n : Counts) (b : Marks) : Prop :=
  ∀ (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ),
    let D : ℝ := extent (seek side n outputs inputs w.val.1 w.val.2 z)
    let M := lineScore n b z w side
    IsGreatest (pay side u '' choices n b z w side) (M u) ∧
    IsLeast (winners n b z w side u) (scores n b z w side u).2 ∧
    0 ≤ M u ∧ M u ≤ 4 * (1 + |u|) * D ∧
    ∀ v, |M u - M v| ≤ 4 * D * |u-v|

/-- Joint stationarity across sites, windows, real slopes and directions.
The common law of a mark is arbitrary on the catalogue. -/
def ScoreLaws.{u} : Prop :=
  (∀ n, good n → exactDepth n → ∀ b, PointwiseScores n b) ∧
  (∃ read : Counts × Marks → ScoreField, Measurable read ∧
    ∀ n, good n → exactDepth n → ∀ b, read (n,b) = scores n b) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    (∀ d : ℤ, IdentDistrib (fun ω => shift d (scores (N ω) (B ω)))
      (fun ω => scores (N ω) (B ω)) P P) ∧
    ∀ z (w : Window) side u,
      let T := (w.val.2 : ℝ) - w.val.1
      let M := fun v ω => lineScore (N ω) (B ω) z w side v
      Integrable (M u) P ∧ 0 ≤ (∫ ω, M u ω ∂P) ∧
      (∫ ω, M u ω ∂P) ≤ 96 * Real.exp 1 * (1 + |u|) * T ∧
      ∀ v, (∫ ω, |M u ω - M v ω| ∂P) ≤ 96 * Real.exp 1 * |u-v| * T

end TetrominoDeposition.Cell
