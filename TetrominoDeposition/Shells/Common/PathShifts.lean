/-
Le Chen. A fixed family of integer centres for short ranges. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Diameter.GridCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Diameter (grid grid_cover grid_card)

/-- Round a half-width grid upwards, so a centre can be chosen weakly
to the right of the leftmost visit. -/
def shifts (W : ℝ) : Finset ℤ :=
  (grid 7).image (fun j : ℤ => -⌊(j:ℝ)*(W/2)⌋)

lemma shifts_card (W : ℝ) : (shifts W).card ≤ 100 := by
  have h : ((grid 7).card : ℝ) ≤ 100 :=
    (grid_card (x := 7) (by norm_num)).trans (by norm_num)
  unfold shifts
  exact Finset.card_image_le.trans (show (grid 7).card ≤ 100 by exact_mod_cast h)

namespace Path

lemma centre {x y W : ℝ} (hW : 4 ≤ W) (hx : |x-y| ≤ 3*W) :
    ∃ i ∈ shifts W, x ≤ y+i ∧ y+i ≤ x+W := by
  have hw : 0 < W/2 := by linarith
  have he : |y-x| ≤ (7-1)*(W/2) := by rw [abs_sub_comm]; linarith
  let j := ⌊(y-x)/(W/2)⌋
  obtain ⟨hj,hb⟩ := grid_cover hw he
  have hl : (j:ℝ)*(W/2) ≤ y-x := (le_div_iff₀ hw).mp (Int.floor_le _)
  have hr : y-x-(j:ℝ)*(W/2) ≤ W/2 := (abs_le.mp hb).2
  let i := ⌊(j:ℝ)*(W/2)⌋
  have h₁ : (i:ℝ) ≤ (j:ℝ)*(W/2) := Int.floor_le _
  have h₂ : (j:ℝ)*(W/2) < (i:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨-i,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
  rw [Int.cast_neg]
  exact ⟨by linarith,by linarith⟩

end Path

end TetrominoDeposition.Shells.Common
