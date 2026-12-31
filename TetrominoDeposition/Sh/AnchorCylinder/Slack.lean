/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorInteriorTarget
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

variable {S : Scales} {g : ℝ → ℝ} {r : ℝ} {k M : ℕ}

/-- Choose the tolerance before the time, the two offers and the exterior. -/
def tolerance (k M : ℕ) := (M:ℝ)^(-(1:ℝ)/2) / Real.sqrt k

lemma tolerance_pos (hk : 0 < k) (hM : 0 < M) : 0 < tolerance k M := by
  unfold tolerance
  positivity

lemma piece_scale (hs : S.Physical g) (hk : 2400 < k) (hr : 0 < r)
    (ht : S.t₀ ≤ 12*r/k) :
    tolerance k M * S.B r ≤ (M:ℝ)^(-(1:ℝ)/2) * S.B (12*r/k) ∧
    S.W r ≤ (k:ℝ)*S.W (12*r/k) ∧ S.W (12*r/k) ≤ S.W r := by
  have hk' : (2400:ℝ) < k := by exact_mod_cast hk
  have h : (0:ℝ) < k := by linarith
  have hp : 0 < 12*r/k := by positivity
  have hl : 12*r/k ≤ r := (div_le_iff₀ h).mpr (by nlinarith)
  have hu : r/(12*r/k) ≤ k := by
    rw [div_le_iff₀ hp,mul_div_cancel₀ _ h.ne']
    linarith
  have hb := hs.pos _ hp
  have hB : S.B r ≤ Real.sqrt k * S.B (12*r/k) :=
    (div_le_iff₀ hb).mp ((hs.ratios _ _ ht hl).2.2.trans (Real.sqrt_le_sqrt hu))
  refine ⟨?_,(hs.upperWidth ht hl).trans
    (mul_le_mul_of_nonneg_right hu (hs.W_pos hp).le),hs.W_mono hp hl⟩
  calc
    _ ≤ tolerance k M * (Real.sqrt k * S.B (12*r/k)) :=
      mul_le_mul_of_nonneg_left hB (by unfold tolerance; positivity)
    _ = _ := by rw [tolerance,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end TetrominoDeposition.Sh.AnchorCylinder
