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

lemma edge_pos (hw : |w| < a) : 0 < edgeDist a w :=
  lt_min zero_lt_one (sub_pos.mpr hw)

lemma upper_end (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 0 < s) (he : 0 < e)
    (hx : (a-w)*X ≤ s*(v a-v w)+e) :
    X ≤ leftRate v a*s + e/edgeDist a w := by
  have hd : edgeDist a w ≤ a-w := (min_le_right _ _).trans
    (sub_le_sub_left (le_abs_self _) _)
  have hp := edge_pos hw
  have hc : v a-v w ≤ leftRate v a*(a-w) :=
    (left_below hv).mp le_rfl w ((le_abs_self w).trans_lt hw)
  refine (mul_le_mul_iff_right₀ (hp.trans_le hd)).mp ?_
  have h₁ := mul_le_mul_of_nonneg_left hc hs.le
  have h₂ := mul_le_mul_of_nonneg_right hd (div_nonneg he.le hp.le)
  rw [mul_div_cancel₀ _ hp.ne'] at h₂
  linarith

lemma displacement_bound (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hx : X ∈ allowed v a s w e) :
    |X| ≤ leftRate v a*s + e/edgeDist a w := by
  have hp := (abs_nonneg w).trans_lt hw
  have ha : -a ≤ a := by linarith
  refine abs_le.mpr ⟨?_,upper_end hv hw hs he (hx a ⟨ha,le_rfl⟩)⟩
  have hn : |-w| < a := by simpa
  have hu : (a- -w)* -X ≤ s*(v a-v (-w))+e := by
    have h := hx (-a) ⟨le_rfl,ha⟩
    rw [hf] at h ⊢
    linarith
  have hh := upper_end hv hn hs he hu
  simp only [edgeDist,abs_neg] at hh
  exact neg_le.mp hh

end Chord

end TetrominoDeposition.Cell
