/-
Le Chen. III.3 and the supporting slopes used in A1. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.CutMassTarget
public import TetrominoDeposition.Cell.HalfSwapLaw
public import TetrominoDeposition.Shells.Diameter.Regions
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical (Clocks Counts)
open Shells
open Shells.Variables (Scales Shape)

universe u

namespace SlabCost

/-- On the ordinary axis of square anchors every recorded decision earns
one, including moves in either direction and stays. -/
def cost (v : ℝ) (p : History) : ℝ := v * p.duration - Anchor.pay p

/-- III.3 on a single slab, with both layers at each endpoint.
The comparison from below constrains every path. The comparison from
above supplies a path in the small cone above the budget threshold. -/
def Comparison (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (a T y u : ℝ) (X : Cell.AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d →
    a ≤ time c → time d ≤ a+T → time c < time d →
    ∀ i j : ℤ,
      let h := time d - time c
      let z := (j : ℝ) - i
      let A := Interior.allowance S T y u h i j
      (∀ p, Endpoints X none c d i j p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ cost v p) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none c d i j p ∧
        cost v p ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

end SlabCost

/-- Square analogue of the slab estimate. Shape.Valid uses the same
speed g as the inverse scale. It includes the supporting slope inequality
with B₀ chosen before the relative tolerance. All slab estimates use the
two independent half axes with ordinary full anchor moves. -/
def AnchorSlabCosts : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    (∀ z : ℝ, g (-z) = g z) ∧
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) (1/4),
      ∃ (F : Shape) (C : ℝ) (k : ℕ), F.Valid S g B₀ ∧ 1 ≤ C ∧ 1 ≤ k ∧
        ∀ T : ℝ, 1 ≤ T → ∀ a y u : ℝ, 1 ≤ u →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            let f := Cell.stored N (fun _ => full)
            ∃ E : Set Cell.AxisZ, MeasurableSet E ∧
              (Diameter.Region.mk a (a+T) univ).Local (fun X => X ∈ E) ∧
              (P.prod P).real {ω | Prod.map f f ω ∉ E} ≤ C * Real.exp (-u) ∧
              ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ E →
                SlabCost.Comparison S (g 0) F ε C k a T y u X

end TetrominoDeposition.Sh
