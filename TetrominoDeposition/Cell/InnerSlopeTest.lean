/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.TiltDistance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma test_at_near (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hy : y ∈ Icc (-a) a) (hx : x ∈ nearSlopes v a s X h)
    (hY : Y ∈ allowed v a s y h) :
    (x-y)*(Y-X) ≤ 2*h := by
  have he := hx.2
  have hm := best_le hv ha s X hy
  unfold objective at he hm
  linarith [hY x hx.1]

lemma middle_test (hv : ConvexOn ℝ univ v) (ha : 0 < a)
    (hd : 0 < d) (hy : y ∈ Icc (-a) a) (hl : y-d/4 ∈ nearSlopes v a s X h)
    (hr : y+d/4 ∈ nearSlopes v a s X h) (hY : Y ∈ allowed v a s y h) :
    d*|Y-X| ≤ 8*h := by
  rw [← abs_of_pos hd,← abs_mul]
  exact abs_le.mpr ⟨by linarith [test_at_near hv ha hy hl hY],
    by linarith [test_at_near hv ha hy hr hY]⟩

lemma price_error {E : ℝ} (hh : 0 < h) (hE : 0 ≤ E)
    (ht : |w-y| * h ≤ d*(E+h)) (hb : d*|Y-X| ≤ 8*h) :
    (y-w)*(Y-X) ≤ 8*(E+h) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm y w]
  apply le_of_mul_le_mul_right _ hh
  linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (Y-X)),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ E+h by positivity)]

end Chord

end TetrominoDeposition.Cell
