/- Le Chen. Statement of P:ring-variance, the variance decomposition on a ring. Book, Chapter 1.
Statement only. -/
module

public import TetrominoDeposition.Ring.ModelTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

/-- The profile, from the empty ring, after m launches in chronological order.
Launch k has anchor x k and mark g k. -/
def dropProfile {m : ℕ} (x : Fin m → ZMod L) (g : Fin m → Mark) : Surface L :=
  run (List.ofFn fun k => (x k, g k)) 0

/-- Var H(0) = E W² + Var H̄, with the three terms finite. -/
def VarianceSum (P : Measure Ω) (H : Ω → Surface L) : Prop :=
  MemLp (fun ω => H ω 0) 2 P ∧ Integrable (fun ω => widthSq (H ω)) P ∧
  MemLp (fun ω => mean (H ω)) 2 P ∧
  variance (fun ω => H ω 0) P =
    (∫ ω, widthSq (H ω) ∂P) + variance (fun ω => mean (H ω)) P

/-- Independent marks of law μ, one for each launch in chronological order. -/
def RingMarks {ι : Type} (μ : Measure Mark) (P : Measure Ω) (G : Ω → ι → Mark) : Prop :=
  iIndepFun (fun k ω => G ω k) P ∧ ∀ k, HasLaw (fun ω => G ω k) μ P

/-- Fixed count: n independent uniform anchors, and marks independent of them. -/
def CountRun (μ : Measure Mark) (P : Measure Ω) (n : ℕ)
    (X : Ω → Fin n → ZMod L) (G : Ω → Fin n → Mark) : Prop :=
  iIndepFun (fun k ω => X ω k) P ∧
  (∀ k, HasLaw (fun ω => X ω k) (uniformOn (univ : Set (ZMod L))) P) ∧
  RingMarks μ P G ∧ IndepFun X G P

/-- Independent rate-one Poisson clocks, one at each of the L anchors. -/
def RingClocks (P : Measure Ω) (N : Ω → SiteCounts L) : Prop :=
  Measurable N ∧
  (∀ᵐ ω ∂P, ∀ i, N ω i 0 = 0 ∧ Monotone (N ω i) ∧ IsCadlag (N ω i)) ∧
  iIndepFun (fun i ω => N ω i) P ∧
  (∀ i, HasIndepIncrements (fun t ω => N ω i t) P) ∧
  ∀ i, ∀ s t : Time, s ≤ t →
    HasLaw (fun ω => N ω i t - N ω i s) (poissonMeasure (t - s)) P

/-- Up to time t the clocks n ring exactly at the times τ 0 < τ 1 < ..., and the
ring at τ k is at the anchor x k. -/
def LaunchTimes (n : SiteCounts L) (t : Time) {m : ℕ}
    (x : Fin m → ZMod L) (τ : Fin m → Time) : Prop :=
  StrictMono τ ∧ (∀ k, τ k ≤ t) ∧
  ∀ s ≤ t, ∀ i, n i s = (Finset.univ.filter fun k => x k = i ∧ τ k ≤ s).card

/-- Poisson time: H is the profile at time t. The marks, numbered in the order of
the launches, are independent of the clocks. -/
def ClockRun (μ : Measure Mark) (P : Measure Ω) (t : Time)
    (N : Ω → SiteCounts L) (G : Ω → ℕ → Mark) (H : Ω → Surface L) : Prop :=
  RingClocks P N ∧ RingMarks μ P G ∧ IndepFun N G P ∧
  ∀ᵐ ω ∂P, ∃ (m : ℕ) (x : Fin m → ZMod L) (τ : Fin m → Time),
    LaunchTimes (N ω) t x τ ∧ H ω = dropProfile x fun k => G ω k

/-- P:ring-variance, for every jar and every admissible ring: at a fixed count
n ≥ 1, and at a fixed time t ≥ 0 under the clocks. -/
def RingVarianceTarget.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P],
      (∀ n : ℕ, 1 ≤ n → ∀ (X : S → Fin n → ZMod L) (G : S → Fin n → Mark),
        CountRun μ P n X G → VarianceSum P fun ω => dropProfile (X ω) (G ω)) ∧
      ∀ (t : Time) (N : S → SiteCounts L) (G : S → ℕ → Mark) (H : S → Surface L),
        ClockRun μ P t N G H → VarianceSum P H

end TetrominoDeposition.Ring
