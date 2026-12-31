/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ExtendedMinimum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

lemma buffered_minimum (hv : ConvexOn ℝ univ v) (hV : 1 < V) (hg : 0 < g)
    (hc : v 0 ≤ g*(V-1)) (hs : ∀ x, (b+g)*|x| ≤ v x)
    (hl : 0 < l) (hX : |X| ≤ b*l) :
    ∃ m, |m| ≤ V-1 ∧ objective v l X m = bestValue v V l X := by
  have hp : 0 < V := by linarith
  obtain ⟨m,_,hmin,h⟩ := best_point hv hp l X
  have h₁ := h 0 ⟨by linarith,by linarith⟩
  have h₂ := mul_le_mul_of_nonneg_left (hs m) hl.le
  have h₃ := mul_le_mul_of_nonneg_left hX (abs_nonneg m)
  have h₄ : m*X ≤ |m| * |X| := by rw [← abs_mul];exact le_abs_self _
  have h₅ := mul_le_mul_of_nonneg_left hc hl.le
  refine ⟨m,(mul_le_mul_iff_right₀ (mul_pos hl hg)).mp ?_,hmin.symm⟩
  unfold objective at h₁
  linarith

lemma shifted_inside (hm : |m| ≤ V-1) (hy : |y-m| ≤ r) (hr : r ≤ 1) : y ∈ Icc (-V) V := by
  have hd := abs_sub_le y m 0
  rw [sub_zero,sub_zero] at hd
  exact abs_le.mp (by linarith)

end Chord

end TetrominoDeposition.Cell
