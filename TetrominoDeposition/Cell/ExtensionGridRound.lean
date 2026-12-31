/-
Le Chen. Sites and paths for the extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridTarget
public import Mathlib.Algebra.Order.Round

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ExtensionGrid

variable {W : ℝ}

lemma rounding (hW : 8 ≤ W) (X C : ℝ) :
    ∃ z : ℤ, ∀ x : ℤ, ∃ i : ℤ,
      |(i:ℝ)| *(W/4) ≤ |(x:ℝ)-X| + W ∧
      |(x:ℝ)-(z+i*⌈W/4⌉:ℤ)-C| ≤ W/2 := by
  let z := round (X-C)
  let D : ℝ := ⌈W/4⌉
  have hd : W/4 ≤ D := Int.le_ceil _
  have he : D < W/4+1 := Int.ceil_lt_add_one _
  have hp : 0 < D := by linarith
  have hz : |X-C-z| ≤ 1/2 := abs_sub_round _
  refine ⟨z,fun x => ?_⟩
  let i := round (((x:ℝ)-z-C)/D)
  have hi : |((x:ℝ)-z-C)/D-i| ≤ 1/2 := abs_sub_round _
  have hs : |(x:ℝ)-z-C-i*D| ≤ D/2 := by
    have hh := mul_le_mul_of_nonneg_right hi hp.le
    have hh' : |(((x:ℝ)-z-C)/D-i)*D| ≤ 1/2*D := by
      rw [abs_mul,abs_of_pos hp]
      exact hh
    rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at hh'
    linarith only [hh']
  refine ⟨i,?_,?_⟩
  · calc
      _ ≤ |(i:ℝ)| * D := by gcongr
      _ = |(i:ℝ)*D| := by rw [abs_mul,abs_of_pos hp]
      _ ≤ |(x:ℝ)-X| + W := by
        obtain ⟨h₁,h₂⟩ := abs_le.mp hs
        obtain ⟨h₃,h₄⟩ := abs_le.mp hz
        exact abs_le.mpr ⟨by linarith [neg_le_abs ((x:ℝ)-X)],by linarith [le_abs_self ((x:ℝ)-X)]⟩
  · push_cast
    change |(x:ℝ)-(z+i*D)-C| ≤ W/2
    rw [show (x:ℝ)-(z+i*D)-C = (x:ℝ)-z-C-i*D by ring]
    exact hs.trans (by linarith)

end ExtensionGrid

end TetrominoDeposition.Cell
