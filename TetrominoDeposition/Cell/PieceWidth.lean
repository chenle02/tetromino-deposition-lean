/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.MiddleTests
public import TetrominoDeposition.Cell.CappedWidth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma enlarge_width (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hE : 0 ≤ E) :
    width v a s w (513*(E+e)) ≤ 513*(1+E/e)*width v a s w e := by
  let F := 513*(1+E/e)
  have hd := div_nonneg hE he.le
  have hp : 1 ≤ F := by unfold F; linarith
  have hi : F*e = 513*(E+e) := by unfold F; field_simp; ring
  have hu := width_scale hv hf hw hs he (zero_lt_one.trans_le hp)
  rw [hi] at hu
  exact (width_mono hv hf hw hs (by positivity) (le_mul_of_one_le_left hs.le hp)
    le_rfl).trans_eq hu

lemma piece_width_le (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hy : |y| < a) (hl : 0 < l) (hs : l ≤ s)
    (hh : 0 < h) (he : 0 < e) (hE : 0 ≤ E)
    (hi : allowed v a l y h ⊆ allowed v a l w (513*(E+e))) :
    width v a (share*l) y (share*h) ≤ 513*(1+E/e)*width v a s w e := by
  have hu := share_lt.le
  refine le_trans (width_mono hv hf hy (mul_pos share_pos hl) (mul_pos share_pos hh)
    (mul_le_of_le_one_left hl.le hu) (mul_le_of_le_one_left hh.le hu)) ?_
  obtain ⟨h₁,h₂⟩ := allowed_endpoints hv hf hy hl hh
  have hp : 0 < 513*(E+e) := by positivity
  exact (width_pair hv hf hw hl hp (hi h₁.1) (hi h₂.1)).trans
    ((width_mono hv hf hw hl hp hs le_rfl).trans (enlarge_width hv hf hw (hl.trans_le hs) he hE))

end Chord

end TetrominoDeposition.Cell
