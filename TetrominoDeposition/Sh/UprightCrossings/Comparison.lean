/-
Le Chen. T:sh-order, I13e–g. The panel cost test on the entire axis. Book, Chapter 20.
Adapts Sh.AnchorCrossings.PartsTarget.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing.Parts

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales kappa)
open Shells.Diameter (Region)
open Shells.Lines (Clock Change Coupled Adds)

/-- III.3 at relative error 1/8. Both inequalities use the normalized upright payment. -/
def Comparison (S : Scales) (v : ℝ) (Φ : ℝ → ℝ → ℝ) (q C : ℝ) (k : ℕ)
    (a T y u : ℝ) (X : AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d →
    a ≤ time c → time d ≤ a+T → time c < time d → ∀ i j : ℤ,
    let h := time d - time c
    let x := (j:ℝ) - i
    let A := Interior.allowance S T y u h i j
    (∀ p, Endpoints X none c d i j p →
      (1-1/8) * Φ h x - C * S.errB h * A^k ≤ cost v p) ∧
    (|x| ≤ q*h → C * A^k ≤ h → ∃ p, Endpoints X none c d i j p ∧
      cost v p ≤ (1+1/8) * Φ h x + C * S.errB h * A^k)

end TetrominoDeposition.Sh.Upright.Crossing.Parts
