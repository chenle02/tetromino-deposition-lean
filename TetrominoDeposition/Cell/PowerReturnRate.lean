/-
Le Chen. The rate: what convexity and the doubling condition give. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

namespace Return

variable {I : ℝ → ℝ} {b : ℝ}

/-- A convex rate that vanishes at 0 at least doubles when the gain doubles. -/
lemma rate_double (hI : ConvexOn ℝ (Ici 0) I) (h0 : I 0 = 0) (hb : 0 < b) :
    2 * I b ≤ I (2*b) := by
  have h := hI.slope_mono_adjacent (x := 0) (y := b) (z := 2*b) (mem_Ici.2 le_rfl)
    (mem_Ici.2 (by linarith)) hb (by linarith)
  rw [h0, sub_zero, sub_zero, show 2*b - b = b by ring, div_le_div_iff_of_pos_right hb] at h
  linarith

/-- I(x)/x is nondecreasing: convexity at zero. -/
lemma rate_ray (hI : ConvexOn ℝ (Ici 0) I) (h0 : I 0 = 0) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : I x * y ≤ I y * x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h := hI.slope_mono_adjacent (x := 0) (y := x) (z := y) (mem_Ici.2 le_rfl)
    (mem_Ici.2 (by linarith)) hx hlt
  rw [h0, sub_zero, sub_zero, div_le_div_iff₀ hx (by linarith)] at h
  linarith

/-- Slightly below b the rate loses at most 7 percent (book: 0.93). -/
lemma rate_below (hI : ConvexOn ℝ (Ici 0) I) (hb : 0 < b) (hd : I (2*b) ≤ 8 * I b) :
    0.93 * I b ≤ I (0.99*b) := by
  have h := hI.slope_mono_adjacent (x := 0.99*b) (y := b) (z := 2*b)
    (mem_Ici.2 (by positivity)) (mem_Ici.2 (by linarith)) (by linarith) (by linarith)
  rw [show b - 0.99*b = 0.01*b by ring, show 2*b - b = b by ring,
    div_le_div_iff₀ (by positivity) hb] at h
  nlinarith

/-- Slightly above b the rate gains at most 1.5 percent (book: 1.014). -/
lemma rate_above (hI : ConvexOn ℝ (Ici 0) I) (hm : MonotoneOn I (Ici 0)) (hb : 0 < b)
    (hd : I (2*b) ≤ 8 * I b) : I (1.002*b) ≤ 1.015 * I b := by
  have h := hI.slope_mono_adjacent (x := b) (y := 1.002*b) (z := 2*b)
    (mem_Ici.2 hb.le) (mem_Ici.2 (by linarith)) (by linarith) (by linarith)
  have g : I b ≤ I (1.002*b) := hm (mem_Ici.2 hb.le) (mem_Ici.2 (by positivity)) (by linarith)
  rw [show 1.002*b - b = 0.002*b by ring, show 2*b - 1.002*b = 0.998*b by ring,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  nlinarith

end Return

end TetrominoDeposition.Cell
