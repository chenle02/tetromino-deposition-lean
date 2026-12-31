/-
Le Chen. The signed displacement price on a slab. Book, Chapter 16 (E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Interface

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

variable {w t : Time} {n : Counts} {a : Marks} {x y q : ℤ} {cs : List ℤ}
  {v b p l ζ z τ d r : ℝ}

/-- The physical input is the junction at the left end of the slab. -/
lemma input_objective (hb : 0 < b) (hr : Route n a w y (Ioc w (w+t)) cs x q)
    (hy : |(y : ℝ) - z| ≤ b^2) :
    ((q : ℝ) - (t : ℝ)*v)/b + τ * |((x : ℝ) - y)/b^2| ∈
      modObjSet n a w t v b τ z := by
  have hzero : Route n a w x (Ioc w w) [] x 0 :=
    Route.stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim
  refine ⟨x,y,q,cs,w,false,x,hr,hy,⟨le_rfl,le_self_add⟩,?_,?_⟩
  · exact ⟨cs,[],q,0,hr,hzero,(List.append_nil _).symm,(zero_add _).symm⟩
  · rw [abs_div, abs_of_pos (pow_pos hb 2)]

lemma price_below (hpl : l < p) (hd : d < 1 - ζ/4) (hζ : 0 < ζ) :
    p * (d-1) + l * |d-1| ≤ -(p-l) * (ζ/4) := by
  rw [abs_of_neg (show d-1 < 0 by linarith only [hd,hζ])]
  linarith only [mul_le_mul_of_nonneg_left hd.le (sub_nonneg.mpr hpl.le)]

lemma price_above (hl : 0 < l) (hpl : l < p) (hr : 0 ≤ r) (hd : d-1 ≤ r) :
    p * (d-1) + l * |d-1| ≤ (p+l) * r := by
  rcases le_total 0 (d-1) with h | h
  · rw [abs_of_nonneg h, ← add_mul]
    exact mul_le_mul_of_nonneg_left hd (add_nonneg (hl.le.trans hpl.le) hl.le)
  rw [abs_of_nonpos h]
  exact le_trans (show p * (d-1) + l * -(d-1) ≤ 0 by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpl.le) h])
    (mul_nonneg (add_nonneg (hl.le.trans hpl.le) hl.le) hr)

lemma price_range (hl : 0 < l) (hpl : l < p) (d : ℝ) :
    p * (d-1) + l * |d-1| ≤ (p+l) * |d| :=
  price_above hl hpl (abs_nonneg _) ((sub_le_self _ zero_le_one).trans (le_abs_self _))

end TetrominoDeposition.Cell.PhysicalStrictDrop
