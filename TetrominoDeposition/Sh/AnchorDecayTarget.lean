/-
Le Chen. T:sh-order. Power decay of the admissible slope, the first half of
E:sh-scales-4 (S3 of P:sh-scales). Book, Chapter 20, proof, with the inputs E:sh-scales-6 and
E:sh-scales-7. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorSecantsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical

universe u

/-- E:sh-scales-6. In a duration r back from the output zero, the best reward and the
distance of a reachable input have exponential tails beyond a multiple of 1 + r. -/
def PathTail : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ (r : Time) (z : ℝ), C * (1 + r) ≤ z →
        P.real {ω | ∃ (x : ℤ) (q : ℝ), best 1 (N ω) full 0 r x 0 = ↑q ∧
          (z < q ∨ z < |(x : ℝ)|)} ≤ C * Real.exp (-(c * z))

/-- E:sh-scales-7 for the flat deviation L. The middle inequality 1 + L ≤ B holds for
every Q4 envelope by its definition. An upper bound on L gives the one on B after
decreasing γ. -/
def DeviationBounds : Prop :=
  ∃ γ c C : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ T : Time, 1 ≤ T →
        c * ((T : ℝ) / Real.log (2 + T)) ^ (1 / 4 : ℝ) ≤ 1 + anchorMad P N T 0 ∧
        1 + anchorMad P N T 0 ≤ C * (T : ℝ) ^ (1 / 2 - γ)

/-- First half of E:sh-scales-4, for the speed and flat deviations of the clocks. For each
sufficiently small cap, every envelope with that cap decays like a power at all real ages
at least one. -/
def AnchorDecay : Prop :=
  ∀ (g : ℝ → ℝ) (L : Time → ℝ),
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      anchorSpeed P N = g ∧ ∀ t : Time, anchorMad P N t 0 = L t) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h₀ ∈ Ioc 0 δ, ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
      ∀ B h : Time → ℝ, AnchorEnvelope g L B h h₀ →
        ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)

/-- **Q5d.** The decay follows from E1–E3, S1–S2 and the inputs E:sh-scales-6 and -7.
E:sh-scales-12 at the envelope scales is the last clause of AnchorDisplacement in Q4. -/
def AnchorDecayFromInputs : Prop :=
  AnchorGrowth.{u} → AnchorEquilibrium.{u} → AnchorStrict.{u} → AnchorScales.{u} →
    PathTail.{u} → DeviationBounds.{u} → AnchorDecay.{u}

end TetrominoDeposition.Sh
