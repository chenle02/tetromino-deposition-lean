/-
Le Chen. A local form of the variation bound for strip changes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Interface
public import Mathlib.Algebra.Order.Round

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

/-- Stay in the current band if possible and otherwise round the change.
The residual error on the left pays for the next step. -/
lemma round_change {ζ : ℝ} (hz : 0 < ζ) (D : ℝ) :
    ∃ i : ℤ, |D - ζ*i| ≤ ζ ∧ ζ*|(i:ℝ)| + 3*|D - ζ*i| ≤ 3*|D| := by
  by_cases h : |D| ≤ ζ
  · exact ⟨0,by simpa,by simp⟩
  let i := round (D/ζ)
  have hi : |D - ζ*i| ≤ ζ/2 := by
    have he := mul_le_mul_of_nonneg_left (abs_sub_round (D/ζ)) hz.le
    rwa [← abs_of_pos hz, ← abs_mul, abs_of_pos hz, mul_sub, mul_div_cancel₀ _ hz.ne',
      ← mul_div_assoc, mul_one] at he
  have he : ζ*|(i:ℝ)| ≤ |D| + |D-ζ*i| := by
    have htri := abs_sub D (D-ζ*(i:ℝ))
    rwa [sub_sub_cancel, abs_mul, abs_of_pos hz] at htri
  exact ⟨i, by linarith, by linarith⟩

def offset (b : ℝ) (y : ℤ) (z : ℝ) : ℝ := |(y:ℝ) - z| / b^2

lemma next_band {b ζ : ℝ} (hb : 0 < b) (hz : 0 < ζ) (x y : ℤ) (z : ℝ) :
    ∃ i : ℤ, |(x:ℝ) - (z + (1 + ζ*i)*b^2)| ≤ ζ*b^2 ∧
      ζ/3*|(i:ℝ)| + offset b x (z + (1 + ζ*i)*b^2) ≤
        offset b y z + |((x:ℝ)-y)/b^2 - 1| := by
  let D := ((x:ℝ)-z)/b^2 - 1
  obtain ⟨i,hi,hj⟩ := round_change hz D
  have hsq := sq_pos_of_pos hb
  have he : |D-ζ*i| = offset b x (z + (1+ζ*i)*b^2) := by
    unfold D offset
    rw [← abs_of_pos hsq, ← abs_div, abs_of_pos hsq]
    congr 1
    field_simp
    ring
  have hd : |D| ≤ offset b y z + |((x:ℝ)-y)/b^2 - 1| := by
    unfold offset
    have ht := abs_add_le (((y:ℝ)-z)/b^2) (((x:ℝ)-y)/b^2 - 1)
    rw [abs_div,abs_of_pos hsq] at ht
    refine le_trans (le_of_eq ?_) ht
    unfold D
    congr 1
    ring
  rw [he] at hi hj
  exact ⟨i, (div_le_iff₀ hsq).mp hi, by linarith only [hd,hj]⟩

end TetrominoDeposition.Cell.PhysicalStrictDrop
