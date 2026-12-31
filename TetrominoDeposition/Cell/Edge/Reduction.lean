/-
Le Chen. The edge chord, module 1: equality of the chord at one slope forces the edge profile
v(u) = v(0) + α|u|; a strict chord gives a margin ω. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.EdgeChordTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.Edge

variable {v : ℝ → ℝ} {a z : ℝ}

/-- Equality of the chord at one positive slope forces the edge profile on
the right half line: convexity beyond `z`, the Lipschitz bound below it. -/
lemma edge_right (hc : ConvexOn ℝ univ v) (hl : ∀ u w, |v u - v w| ≤ a * |u - w|)
    (hz : 0 < z) (he : a * z ≤ v z - v 0) {u : ℝ} (hu : 0 ≤ u) :
    v u = v 0 + a * u := by
  have up : v u - v 0 ≤ a * u := by
    have := hl u 0; rw [sub_zero, abs_of_nonneg hu] at this
    exact (abs_le.mp this).2
  refine le_antisymm (by linarith) ?_
  rcases le_total u z with h | h
  · have := hl z u; rw [abs_of_nonneg (by linarith : 0 ≤ z - u)] at this
    linarith [(abs_le.mp this).2]
  · -- z is a convex combination of 0 and u
    have hu0 : 0 < u := lt_of_lt_of_le hz h
    have hθ0 : 0 ≤ z / u := div_nonneg hz.le hu0.le
    have hθ1 : z / u ≤ 1 := (div_le_one hu0).mpr h
    have hcv := hc.2 (mem_univ u) (mem_univ 0) hθ0 (by linarith : 0 ≤ 1 - z / u)
      (by ring)
    have hz' : z / u * u + (1 - z / u) * 0 = z := by field_simp; ring
    simp only [smul_eq_mul, hz'] at hcv
    -- v z ≤ (z/u) v u + (1 - z/u) v 0, so u (v z - v 0) ≤ z (v u - v 0)
    have key : u * (v z - v 0) ≤ z * (v u - v 0) := by
      have := mul_le_mul_of_nonneg_left hcv hu0.le
      have e : u * (z / u * v u + (1 - z / u) * v 0) = z * v u + (u - z) * v 0 := by
        field_simp
      nlinarith [e]
    have : u * (a * z) ≤ z * (v u - v 0) := le_trans (by nlinarith) key
    nlinarith

/-- The edge profile on the whole line, by evenness. -/
lemma edge_profile (hc : ConvexOn ℝ univ v) (hl : ∀ u w, |v u - v w| ≤ a * |u - w|)
    (hev : ∀ u, v (-u) = v u) (hz : 0 < z) (he : a * z ≤ v z - v 0) (u : ℝ) :
    v u = v 0 + a * |u| := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]; exact edge_right hc hl hz he h
  · rw [abs_of_nonpos h, ← hev u]; exact edge_right hc hl hz he (by linarith)

/-- A strict chord gives a margin in (0,1). -/
lemma margin (ha : 0 < a) (hz : 0 < z) (hs : v z - v 0 < a * z) :
    ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧ v z - v 0 ≤ a * (1 - ω) * z := by
  have haz : 0 < a * z := mul_pos ha hz
  set ω := min (1/2) (1 - (v z - v 0) / (a * z))
  have hq : (v z - v 0) / (a * z) < 1 := (div_lt_one haz).mpr hs
  refine ⟨ω, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _)
    (by norm_num), ?_⟩
  have hω : ω ≤ 1 - (v z - v 0) / (a * z) := min_le_right _ _
  have : (v z - v 0) / (a * z) ≤ 1 - ω := by linarith
  calc v z - v 0 = (v z - v 0) / (a * z) * (a * z) := by field_simp
    _ ≤ (1 - ω) * (a * z) := by gcongr
    _ = a * (1 - ω) * z := by ring

end TetrominoDeposition.Cell.Edge
