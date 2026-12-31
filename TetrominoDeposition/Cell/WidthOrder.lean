/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.WidthBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma width_mono (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hst : s ≤ t) (hed : e ≤ d) :
    width v a s w e ≤ width v a t w d := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hf hw hs he
  have hh := width_pair hv hf hw (hs.trans_le hst) (he.trans_le hed)
    (longer_support hv hst hed hl.1) (longer_support hv hst hed hr.1)
  rw [add_sub_add_right_eq_sub] at hh
  exact hh

lemma scaled_allowed (hk : 0 < k) (hx : X ∈ allowed v a s w e) :
    k*X ∈ allowed v a (k*s) w (k*e) := by
  intro x h
  linarith [mul_le_mul_of_nonneg_left (hx x h) hk.le]

lemma width_scaled_le (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hk : 0 < k) :
    k*width v a s w e ≤ width v a (k*s) w (k*e) := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hf hw hs he
  rw [width,mul_sub]
  exact width_pair hv hf hw (mul_pos hk hs) (mul_pos hk he) (scaled_allowed hk hl.1)
    (scaled_allowed hk hr.1)

lemma width_scale (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hk : 0 < k) :
    width v a (k*s) w (k*e) = k*width v a s w e := by
  refine le_antisymm ?_ (width_scaled_le hv hf hw hs he hk)
  have hh := width_scaled_le hv hf hw (mul_pos hk hs) (mul_pos hk he) (inv_pos.mpr hk)
  rw [inv_mul_cancel_left₀ hk.ne',inv_mul_cancel_left₀ hk.ne'] at hh
  simpa only [mul_inv_cancel_left₀ hk.ne'] using mul_le_mul_of_nonneg_left hh hk.le

end Chord

end TetrominoDeposition.Cell
