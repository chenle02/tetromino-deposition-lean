/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.AllowedCompact

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma width_pair (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e)
    (hx : X ∈ allowed v a s w e) (hy : Y ∈ allowed v a s w e) :
    Y-X ≤ width v a s w e := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hf hw hs he
  exact sub_le_sub (hr.2 hy) (hl.2 hx)

lemma width_lower (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    e/a ≤ width v a s w e := by
  have ha := (abs_nonneg w).trans_lt hw
  have hp : 0 < e/(2*a) := by positivity
  refine le_trans ?_ (width_pair hv hf hw hs he
    (support_band hv ha hw hs (k:=-(e/(2*a))) (by rw [abs_neg,abs_of_pos hp]))
    (support_band hv ha hw hs (k:=e/(2*a)) (by rw [abs_of_pos hp])))
  exact le_of_eq (by ring)

lemma width_upper (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    width v a s w e ≤ 2*leftRate v a*s + 2*e/edgeDist a w := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hf hw hs he
  have h₁ := (abs_le.mp (displacement_bound hv hf hw hs he hl.1)).1
  have h₂ := (abs_le.mp (displacement_bound hv hf hw hs he hr.1)).2
  unfold width
  rw [mul_div_assoc]
  linarith

end Chord

end TetrominoDeposition.Cell
