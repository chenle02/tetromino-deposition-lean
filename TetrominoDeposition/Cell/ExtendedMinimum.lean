/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.EdgeMinimum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Classical

variable {v : ℝ → ℝ} {a l V h X θ b g r e x y z p Z d m : ℝ}

lemma extension_price (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (ha : 0 < a) (hl : 0 < l) (hd : 0 < d) (he : 0 ≤ e)
    (hx : |X| ≤ leftRate v a*l+e) (hp : x ∈ Icc (-(a+d)) (a+d)) :
    bestValue v a l X - d*e ≤ objective v l X x := by
  rcases lt_or_ge x (-a) with h|h
  · have h₁ := edge_cost_neg hv hf hl h.le ((neg_le_abs X).trans hx)
    have h₂ := mul_le_mul_of_nonneg_right (by linarith [hp.1] : -x-a ≤ d) he
    linarith [best_le hv ha l X (show -a ∈ Icc (-a) a from ⟨le_rfl,by linarith⟩)]
  rcases le_or_gt x a with h'|h'
  · exact (sub_le_self _ (mul_nonneg hd.le he)).trans (best_le hv ha l X ⟨h,h'⟩)
  have h₁ := edge_cost hv hl h'.le ((le_abs_self X).trans hx)
  have h₂ := mul_le_mul_of_nonneg_right (by linarith [hp.2] : x-a ≤ d) he
  linarith [best_le hv ha l X (show a ∈ Icc (-a) a from ⟨by linarith,le_rfl⟩)]

end Chord

open Chord

theorem extendSlopes : ExtendSlopes := by
  intro v hv hf a d l X e ha hd hl he h₁ h₂
  have hb := add_pos ha hd
  obtain ⟨x,hx,hm,_⟩ := best_point hv hb l X
  have hg (y : ℝ) := hm.symm.trans_le (minimum_global hv hf hb hl h₂ y)
  refine ⟨x,hx,hg,?_⟩
  intro V hV
  have hp := hb.trans_le hV
  obtain ⟨y,_,hy,_⟩ := best_point hv hp l X
  have hh := (hg y).trans_eq hy.symm
  exact ⟨(extension_price hv hf ha hl hd he h₁ hx).trans hh,
    le_antisymm (best_le hv hp l X ⟨(neg_le_neg hV).trans hx.1,hx.2.trans hV⟩) hh⟩

end TetrominoDeposition.Cell
