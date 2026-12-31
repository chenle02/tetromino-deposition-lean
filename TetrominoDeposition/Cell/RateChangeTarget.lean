/-
Le Chen. A higher launch rate in a deterministic region: independent extra launches at rate λ
in finitely many boxes have, relative to the original field, the density (1 + λ)^N e^(−λ|A|).
Statement only. Book, Chapter 15 (in the proof of L:power-rate).
-/
module

public import TetrominoDeposition.Cell.FreshTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

universe u v

namespace Extra

/-- A region: finitely many boxes, each a tag (site and colour) with the time
interval (s, t], s ≤ t, and two boxes at the same tag disjoint in time. -/
def Proper (O : Finset Observation) : Prop :=
  (∀ o ∈ O, o.2.1 ≤ o.2.2) ∧
  ∀ o ∈ O, ∀ o' ∈ O, o ≠ o' → o.1 = o'.1 → Disjoint (Ioc o.2.1 o.2.2) (Ioc o'.2.1 o'.2.2)

/-- The time spent in the boxes at the tag p up to the time u. -/
def elapsed (O : Finset Observation) (p : Tag) (u : Time) : Time :=
  ∑ o ∈ O, if o.1 = p then min u o.2.2 - min u o.2.1 else 0

/-- The extra launches: a second clock field run at the speed lam inside the
boxes and stopped outside. -/
def added (lam : Time) (O : Finset Observation) (y : ClockField) : ClockField :=
  fun p u => y p (lam * elapsed O p u)

/-- N_A: the number of launches of the field in the boxes. -/
def count (O : Finset Observation) (x : ClockField) : ℕ :=
  ∑ o ∈ O, (x o.1 o.2.2 - x o.1 o.2.1)

/-- |A|: the length of each box weighted by the launch rate of its colour. -/
def size (α : unitInterval) (O : Finset Observation) : ℝ :=
  ∑ o ∈ O, (intensity α o.1.2 : ℝ) * ((o.2.2 : ℝ) - o.2.1)

/-- The density (1 + lam)^N e^(−lam |A|). -/
def density (α : unitInterval) (lam : Time) (O : Finset Observation) (x : ClockField) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + (lam : ℝ)) ^ count O x * Real.exp (-((lam : ℝ) * size α O)))

end Extra

open Extra

/-- Two independent clock fields at the same fraction, on any two clock
spaces. Adding to the first the second one run at the speed lam ≥ 0 inside a
proper region and stopped outside gives, for every measurable test F ≥ 0, the
integral of F against the density on the first space alone. -/
def RateChange : Prop :=
  ∀ (α : unitInterval)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
  ∀ (Ω' : Type v) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (N' : Ω' → Counts) (B' : Ω' → Bits), MarkedClocks α P' N' B' →
  ∀ (lam : Time) (O : Finset Observation), Proper O →
  ∀ F : ClockField → ℝ≥0∞, Measurable F →
    ∫⁻ z, F (fieldOf (N z.1) (B z.1) + added lam O (fieldOf (N' z.2) (B' z.2))) ∂(P.prod P') =
      ∫⁻ ω, F (fieldOf (N ω) (B ω)) * density α lam O (fieldOf (N ω) (B ω)) ∂P

end TetrominoDeposition.Cell
