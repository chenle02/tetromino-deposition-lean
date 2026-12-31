/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ChordGeometryClosure
public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s t w x y z r ε δ τ q k c : ℝ} {P : TailParameters}
  {F : ℝ → ℝ}

def lifted (v : ℝ → ℝ) (a w s x : ℝ) := max 1 (width v a s w x)

lemma lifted_one (v : ℝ → ℝ) (a w s x : ℝ) : 1 ≤ lifted v a w s x :=
  le_max_left _ _

lemma lifted_mono (hv : ConvexOn ℝ univ v) (he : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (hx : 0 < x) (hst : s ≤ t) (hxy : x ≤ y) :
    lifted v a w s x ≤ lifted v a w t y :=
  max_le_max le_rfl (width_mono hv he hw hs hx hst hxy)

lemma lifted_up (hv : ConvexOn ℝ univ v) (he : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (hx : 0 < x) (hk : 1 ≤ k) :
    lifted v a w s (k*x) ≤ k * lifted v a w s x := by
  have hp := zero_lt_one.trans_le hk
  have h := width_mono hv he hw hs (mul_pos hp hx) (le_mul_of_one_le_left hs.le hk) le_rfl
  rw [width_scale hv he hw hs hx hp] at h
  exact max_le (one_le_mul_of_one_le_of_one_le hk (lifted_one _ _ _ _ _))
    (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le))

lemma lifted_down (hv : ConvexOn ℝ univ v) (he : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (hx : 0 < x) (hc : 0 < c) (hc' : c ≤ 1) (hy : c*x ≤ y) :
    c * lifted v a w s x ≤ lifted v a w (c*s) y := by
  have h := width_mono hv he hw (mul_pos hc hs) (mul_pos hc hx) le_rfl hy
  rw [width_scale hv he hw hs hx hc] at h
  unfold lifted
  rw [mul_max_of_nonneg _ _ hc.le,mul_one]
  exact max_le_max hc' h

end Chord

end TetrominoDeposition.Cell
