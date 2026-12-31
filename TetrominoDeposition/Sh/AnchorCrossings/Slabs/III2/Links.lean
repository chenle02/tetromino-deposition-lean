/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofLinks.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Test
public import TetrominoDeposition.Shells.Tilted.UniformJoin

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

/-- The estimate of `LongJoin` with its constants displayed. -/
def LongJoinWith {Ω : Type*} [MeasurableSpace Ω] (D C c ν r₁ : ℝ) (P : Measure Ω)
    (f : Ω → AxisZ) (B : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ e r M z₁ z₂ : ℝ, r₁ ≤ r → 1 ≤ M → |z₁ - z₂| ≤ D * M * B r ^ 2 →
    P.real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      time a = e → time b = e + M * r →
      |(x:ℝ) - z₁| ≤ B r ^ 2 → |(y:ℝ) - z₂| ≤ B r ^ 2 →
      Plane.Reach (f w) v a b x y (C * M * B r)} ≤ C * Real.exp (-(c * M^ν))

/-- The long link in III.1 on the two-sided axis. -/
def TwoBins (v : ℝ) (S : Scales) : Prop :=
  ∀ {D : ℝ}, 1 ≤ D → ∃ C c ν r₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        LongJoinWith D C c ν r₁ (P.prod P)
          (Prod.map (Cell.stored N M) (Cell.stored N M)) S.B v

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
