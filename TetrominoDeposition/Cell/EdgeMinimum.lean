/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ExitStepTarget
public import TetrominoDeposition.Cell.ChordGeometryClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

lemma edge_cost (hv : ConvexOn ℝ univ v) (hl : 0 < l)
    (hx : a ≤ x) (he : X ≤ leftRate v a*l+e) :
    objective v l X a - (x-a)*e ≤ objective v l X x := by
  have h₁ := mul_le_mul_of_nonneg_left (left_support hv a x) hl.le
  have h₂ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx)
  unfold objective
  linarith

lemma edge_cost_neg (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hl : 0 < l) (hx : x ≤ -a) (he : -X ≤ leftRate v a*l+e) :
    objective v l X (-a) - (-x-a)*e ≤ objective v l X x := by
  have h := edge_cost hv hl (show a ≤ -x by linarith) he
  simp only [objective,hf] at h ⊢
  linarith

lemma minimum_global (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (ha : 0 < a) (hl : 0 < l) (he : |X| ≤ leftRate v a*l) (x : ℝ) :
    bestValue v a l X ≤ objective v l X x := by
  rcases lt_or_ge x (-a) with hx|hx
  · have hc := edge_cost_neg hv hf hl hx.le
      (show -X ≤ leftRate v a*l+0 by linarith [neg_le_abs X])
    exact (best_le hv ha l X (show -a ∈ Icc (-a) a from ⟨le_rfl,by linarith⟩)).trans
      (by simpa using hc : objective v l X (-a) ≤ objective v l X x)
  rcases le_or_gt x a with hx'|hx'
  · exact best_le hv ha l X ⟨hx,hx'⟩
  have hc := edge_cost hv hl hx'.le
    (show X ≤ leftRate v a*l+0 by linarith [le_abs_self X])
  exact (best_le hv ha l X (show a ∈ Icc (-a) a from ⟨by linarith,le_rfl⟩)).trans
    (by simpa using hc)

end Chord

end TetrominoDeposition.Cell
