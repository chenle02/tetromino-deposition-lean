/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceTolerance
public import TetrominoDeposition.Cell.ChordGeometryClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma test_band (hv : ConvexOn ℝ univ v) (hw : |w| < a)
    (hl : 0 < l) (hh : 0 < h) (he : h ≤ e) (hE : 0 ≤ E)
    (hm : tiltLoss v a l X w + 56*h ≤ E+56*e)
    (hy : y = w ∨ y ∈ middleBand v a l X h) :
    edgeDist a w*h ≤ 285*edgeDist a y*(E+e) ∧
    allowed v a l y h ⊆ allowed v a l w (513*(E+e)) := by
  have ha := (abs_nonneg w).trans_lt hw
  have hd := edge_pos hw
  have h₁ : 0 < e := hh.trans_le he
  rcases hy with rfl|hy
  · constructor
    · linarith [mul_le_mul_of_nonneg_left he hd.le,
        mul_nonneg hd.le hE,mul_pos hd h₁]
    intro Z hz x hx
    linarith [hz x hx]
  have hx : X ∈ allowed v a l w (E+56*e) :=
    (loss_iff hv ha).mpr (by linarith)
  obtain ⟨h₂,h₃⟩ := middle_comparison hv ha hl hh hw (by positivity) hx y hy
  have hp : 0 < edgeDist a y := by
    by_contra! hn
    linarith [mul_pos hd hh,mul_nonpos_of_nonpos_of_nonneg hn
      (show 0 ≤ E+56*e+h by positivity)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left he hp.le,mul_nonneg hp.le hE]
  intro Z hz x hx'
  linarith [h₃ hz x hx']

lemma test_interior (hw : |w| < a) (hh : 0 < h) (he : 0 < e) (hE : 0 ≤ E)
    (hn : edgeDist a w*h ≤ 285*edgeDist a y*(E+e)) : |y| < a := by
  have hp : 0 < edgeDist a y := by
    by_contra! ht
    linarith [mul_pos (edge_pos hw) hh,mul_nonpos_of_nonpos_of_nonneg ht
      (show 0 ≤ E+e by positivity)]
  exact sub_pos.mp (hp.trans_le (min_le_right _ _))

end Chord

end TetrominoDeposition.Cell
