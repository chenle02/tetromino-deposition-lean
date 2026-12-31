/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.TiltMinimum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma upper_piece (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hθ : 0 < θ) (hy : y ∈ Icc (-a) a) (hx : x ∈ nearSlopes v a s X h)
    (hm : θ*s*v y-θ*h ≤ p+y*Z) (hb : p+x*Z ≤ θ*s*v x+θ*h) :
    (x-y)*(Z-θ*X) ≤ 3*θ*h := by
  have he := hx.2
  have hl := best_le hv ha s X hy
  unfold objective at he hl
  linarith [mul_le_mul_of_nonneg_left (he.trans (add_le_add_left hl h)) hθ.le]

lemma piece_width (hv : ConvexOn ℝ univ v) (ha : 0 < a) (hθ : 0 < θ)
    (hd : 0 < d) (hy : y ∈ Icc (-a) a)
    (hl : y-d/4 ∈ nearSlopes v a s X h) (hr : y+d/4 ∈ nearSlopes v a s X h)
    (hm : θ*s*v y-θ*h ≤ p+y*Z)
    (h₁ : p+(y-d/4)*Z ≤ θ*s*v (y-d/4)+θ*h)
    (h₂ : p+(y+d/4)*Z ≤ θ*s*v (y+d/4)+θ*h) :
    d*|Z-θ*X| ≤ 12*θ*h := by
  rw [← abs_of_pos hd,← abs_mul]
  exact abs_le.mpr ⟨by linarith [upper_piece hv ha hθ hy hl hm h₁],
    by linarith [upper_piece hv ha hθ hy hr hm h₂]⟩

lemma piece_cost {E : ℝ} (hh : 0 < h) (he : 0 ≤ E)
    (ht : |x-y| * h ≤ d*(h+E)) (hz : d*|Z-θ*X| ≤ 12*θ*h) :
    -(12*θ*(h+E)) ≤ (x-y)*(Z-θ*X) := by
  refine (neg_le_neg ?_).trans (neg_abs_le _)
  rw [abs_mul]
  apply le_of_mul_le_mul_right _ hh
  linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (Z-θ*X)),
    mul_le_mul_of_nonneg_right hz (show 0 ≤ h+E by positivity)]

end Chord

end TetrominoDeposition.Cell
