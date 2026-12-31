/-
Le Chen. T:sh-order. Preliminary scales for the square, S1 and S2 of P:sh-scales.
Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorStrictTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Speed

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Preliminary height envelope and largest admissible slope. L is the mean
absolute deviation of the flat score. Only real ages at least one enter. -/
def AnchorEnvelope (g : ℝ → ℝ) (L B h : Time → ℝ) (h₀ : ℝ) : Prop :=
  ∀ T : Time, 1 ≤ T →
    1 ≤ B T ∧ 0 < h T ∧
    IsLUB ((fun r : Time => (1 + L r) * ((T : ℝ) / r) ^ (1 / 8 : ℝ)) '' Icc 1 T) (B T) ∧
    IsGreatest {b : ℝ | b ∈ Icc 0 h₀ ∧ (T : ℝ) * (g b - g 0) ≤ B T} (h T)

/-- The preliminary spatial scale, before the inverse scale is introduced. -/
def envelopeReach (B h : Time → ℝ) (T : Time) : ℝ := B T / h T

/-- All suffixes end at T. Only finite passages can violate the upper bound. -/
def suffixExcess (n : Counts) (T : Time) (J : Set ℤ) (v b l z : ℝ) : Prop :=
  ∃ p : Time, p ≤ T ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
    best 1 n full (T - p) T x y = ↑q ∧
    z * b < q - (p : ℝ) * v + l / 2 * |(x : ℝ) - y|

/-- A maximizing word read backwards from zero visits a site outside the
closed interval of radius R. Every prefix counts, including the full word. -/
def flatEscape (n : Counts) (T : Time) (R : ℝ) : Prop :=
  ∃ (cs : List ℤ) (x : ℤ),
    moves 1 n full 0 0 (Ioc 0 T) cs x (score 1 n full 0 (Cell.initialWindow T) .output 0) ∧
    ∃ k : ℕ, k ≤ cs.length ∧ R < |((cs.take k).sum : ℝ)|

/-- S1. The first event ranges over all durations, the second over one
fixed duration. One connection time works for every prescribed input site. -/
def AnchorDisplacement (P : Measure Ω) (N : Ω → Counts) (v C c : ℝ)
    (B h : Time → ℝ) (τ : Time → Time) : Prop :=
  ∀ T : Time, 1 ≤ T →
    let W := envelopeReach B h T
    (∀ z : ℝ, 1 ≤ z →
      (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ W) →
        P.real {ω | suffixExcess (N ω) T J v (B T) (h T) z} ≤ C * Real.exp (-(c * z))) ∧
      (∀ p : Time, p ≤ T →
        P.real {ω | z * B T < (p : ℝ) * v - anchorScore N p 0 0 ω} ≤ C * Real.exp (-(c * z))) ∧
      P.real {ω | flatEscape (N ω) T (C * z * W)} ≤ C * Real.exp (-(c * z))) ∧
    ∀ x : ℤ, |(x : ℝ)| ≤ W →
      P.real {ω | best 1 (N ω) full 0 (τ T) x 0 < ↑((τ T : ℝ) * v - C * B T)} ≤ 1 / 4

/-- E:sh-scales-2 and the slope comparison. The two endpoints for the slope ratio can occur in
either order. -/
def AnchorRatios (B h : Time → ℝ) (C c ζ : ℝ) : Prop :=
  ∀ t T : Time, 1 ≤ t → t ≤ T →
    let r := (T : ℝ) / t
    let d := (B T / T) / (B t / t)
    r ^ (1 / 8 : ℝ) ≤ B T / B t ∧ B T / B t ≤ C * r ^ (1 - ζ) ∧
    c * r ^ (1 / 8 : ℝ) ≤ envelopeReach B h T / envelopeReach B h t ∧
    envelopeReach B h T / envelopeReach B h t ≤ C * r ∧
    min 1 d ≤ h T / h t ∧ h T / h t ≤ max 1 d

/-- E:sh-scales-3. The initial profile is independent of the clocks.
Use the unpinned evolution and the same clocks for the flat evolution. -/
def AnchorPastBounds (P : Measure Ω) (N : Ω → Counts) (ν : Measure (Profile ℝ))
    (v C : ℝ) (B h : Time → ℝ) : Prop :=
  ∀ t : Time, 1 ≤ t →
    let Y := fun z : Profile ℝ × Ω => run 1 (N z.2) full 0 z.1 t
    (∀ n : ℤ, ∫ p, |p n| ∂ν ≤ C * (B t + |(n : ℝ)| * h t)) ∧
    (∫ z, |Y z 0 - (t : ℝ) * v| ∂ν.prod P) ≤ C * B t ∧
    (∫ z, |grad (Y z) 0 - anchorBond N t 0 0 z.2| ∂ν.prod P) ≤ C * h t

/-- **S1 and S2 of P:sh-scales.** The common speed, deviations and pinned
flat past law are the ones of E1–E3. For each sufficiently small fixed cap
the constants, scales and connection durations precede the clock space. -/
def AnchorScales : Prop :=
  ∃ (g : ℝ → ℝ) (L : Time → ℝ) (ν : Measure (Profile ℝ)),
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      anchorSpeed P N = g ∧ ∀ t : Time, anchorMad P N t 0 = L t) ∧
    AnchorAttains.{u} 0 ν ∧ AnchorGain.{u} (g 0) ν ∧ CommonPast.{u} 0 ν ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h₀ ∈ Ioc 0 δ,
    ∃ (B h : Time → ℝ) (τ : Time → Time) (C c ζ : ℝ),
      0 < C ∧ 0 < c ∧ 0 < ζ ∧ AnchorEnvelope g L B h h₀ ∧
      AnchorRatios B h C c ζ ∧ (∀ T : Time, 1 ≤ T → (τ T : ℝ) ≤ C * T) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        AnchorDisplacement P N (g 0) C c B h τ ∧ AnchorPastBounds P N ν (g 0) C B h

end TetrominoDeposition.Sh
