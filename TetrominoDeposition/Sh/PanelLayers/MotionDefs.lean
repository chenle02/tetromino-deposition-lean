/-
Le Chen. A1 for pairs, Chapter 20. Adapted from Sh/CutMass/Free/{Price,Control} and
Shells/Diameter/Intervals.
-/
module

public import TetrominoDeposition.Sh.AnchorSlabCostsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.PanelLayers

open Shells Shells.Variables
open Cell (AxisZ)
open Sh.SlabCost (cost)

/-- The price cancels against every competitor with the same ordered pair. -/
def Near (X : AxisZ) (a b : Layer) (v e : ℝ) (p : History) : Prop :=
  p.Across X none a b ∧ ∀ q : History, q.Across X none a b → q.start = p.start →
    q.finish = p.finish → cost v p ≤ cost v q + e

/-- Each long enough subinterval has bounded absolute cost and range, including
both faces of a decision at either end. -/
def RangeCost (S : Scales) (v s L : ℝ) (p : History) : Prop :=
  ∀ a b, p.On none a → p.On none b → a ≤ b →
    let h := time b - time a
    s ≤ h →
      |cost v (p.restrict a b)| ≤ L*S.B h ∧
      ∀ c d, p.On none c → p.On none d → c ∈ Icc a b → d ∈ Icc a b →
        |(p.site c : ℝ) - p.site d| ≤ L*S.W h

/-- A single slab event covers every start window, cutoff and ordered pair
with the given displacement allowance. -/
def Controlled (S : Scales) (v K C : ℝ) (k n : ℕ) (a T : ℝ) (y : ℤ) (u : ℝ) (X : AxisZ) : Prop :=
  ∀ D s : ℝ, 1 ≤ D → S.t₀ ≤ s →
    let L := u + Real.log (2 + T/s) + Real.log (2 + D)
    C*L^n ≤ s →
    ∀ c d, IsLayer none c → IsLayer none d → a ≤ time c → time d ≤ a+T →
      let q := time d - time c
      s ≤ q → ∀ i : ℤ, |(i : ℝ) - y| ≤ D*S.W T →
        ∀ p : History, p.start = i → |(p.finish : ℝ) - p.start| ≤ K*S.W q →
          Near X c d v (K*S.B s) p → RangeCost S v s (C*L^k) p

end TetrominoDeposition.Sh.PanelLayers
