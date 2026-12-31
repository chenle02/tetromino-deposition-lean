/-
Le Chen. Statement of T:ring-sign, the sign of the speed difference. Book, Chapter 1.
Statement only.
-/
module

public import TetrominoDeposition.Ring.SpeedTarget
public import TetrominoDeposition.Ring.Rank
public import TetrominoDeposition.Cell.WindowTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- H is almost surely the height on the line from the empty floor at time zero. -/
def FlatLine (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (H : Ω → Time → Profile ℕ) : Prop :=
  ∀ᵐ ω ∂P, Solution raise (N ω) (B ω) 0 0 (H ω)

/-- v is the speed v(0) on the line: the limit of E H_t(0)/t. -/
def LineRate.{u} (μ : Measure Mark) (v : ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (B : S → Marks), Inputs μ P N B →
    ∀ H : S → Time → Profile ℕ, FlatLine P N B H →
      (∀ t, Integrable (fun ω => (H ω t 0 : ℝ)) P) ∧
      Tendsto (fun t : Time => (∫ ω, (H ω t 0 : ℝ) ∂P) / (t : ℝ)) atTop (𝓝 v)

/-- The height at zero on the ring of L sites at time t, from the empty ring. The
clocks are those at 0, ..., L-1. The marks are numbered in the order of the launches. -/
def ringColumn (L : ℕ) [NeZero L] (n : Counts) (b : Marks) (t : Time) : ℝ :=
  height (fun k => (anchor (sites L n) k, b (0, k))) (total (sites L n) t) 0

/-- v is the speed v_L on the ring: the limit of E H_{L,t}(0)/t. -/
def RingRate.{u} (μ : Measure Mark) (L : ℕ) [NeZero L] (v : ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (B : S → Marks), Inputs μ P N B →
      (∀ t, Integrable (fun ω => ringColumn L (N ω) (B ω) t) P) ∧
      Tendsto (fun t : Time => (∫ ω, ringColumn L (N ω) (B ω) t ∂P) / (t : ℝ)) atTop (𝓝 v)

/-- The mean number of cells of a piece. -/
def jarArea (μ : Measure Mark) : ℝ := ∫ g, ((piece g.1).card : ℝ) ∂μ

/-- T:ring-sign. The speeds exist. With interaction they increase strictly with the
width and stay strictly below the line. Without interaction all are the mean area. -/
def RingSignTarget.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], ∃ (line : ℝ) (v : ℕ → ℝ),
    LineRate.{u} μ line ∧
    (∀ (L : ℕ) [NeZero L], Admissible L μ → RingRate.{u} μ L (v L)) ∧
    ∀ L L' : ℕ, Admissible L μ → L < L' →
      (0 < μ {g | Cell.interacting g} → v L < v L' ∧ v L' < line) ∧
      (μ {g | Cell.interacting g} = 0 →
        v L = v L' ∧ v L' = line ∧ line = jarArea μ)

end TetrominoDeposition.Ring
