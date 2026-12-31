/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.LeftRate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma support_band (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hw : |w| < a) (hs : 0 < s)
    (hk : |k| ≤ e/(2*a)) :
    s*leftRate v w+k ∈ allowed v a s w e := by
  intro x hx
  have hh : (x-w)*k ≤ e := by
    calc
      _ ≤ |(x-w)*k| := le_abs_self _
      _ = |x-w| * |k| := abs_mul _ _
      _ ≤ (2*a)*(e/(2*a)) := by
        have he' : |x-w| ≤ 2*a := by
          obtain ⟨hl,hu⟩ := abs_lt.mp hw
          exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        exact mul_le_mul he' hk (abs_nonneg _) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (left_support hv w x) hs.le]

lemma support_inside (hv : ConvexOn ℝ univ v) (hs : 0 < s) (he : 0 < e) (a w : ℝ) :
    s*leftRate v w ∈ allowed v a s w e := by
  intro x _
  linarith [mul_le_mul_of_nonneg_left (left_support hv w x) hs.le]

lemma longer_support (hv : ConvexOn ℝ univ v) (hst : s ≤ t) (hed : e ≤ d)
    (hx : X ∈ allowed v a s w e) : X + (t-s)*leftRate v w ∈ allowed v a t w d := by
  intro x h
  linarith [hx x h,mul_le_mul_of_nonneg_left (left_support hv w x) (sub_nonneg.mpr hst)]

end Chord

end TetrominoDeposition.Cell
