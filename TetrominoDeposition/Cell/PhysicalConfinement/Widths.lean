/-
Le Chen. Transfer the two width bounds to the mesh and the piece tests. Book, Chapter 16
(E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Control

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

variable {b u D c L ζ A z : ℝ} {m : ℕ}

/-- Widths are in squared units. The loss estimate may use the weaker
factor m in place of the square root of m. -/
lemma width_bounds (hm : 1 ≤ m) (hb : 0 < b) (hu : 0 < u)
    (hζ : 0 < ζ) (hζ' : ζ < 1/8)
    (hlo : 1 / (m:ℝ) ≤ u^2 / b^2)
    (hhi : u^2 / b^2 ≤ (1 + ζ/16) / (m:ℝ)) :
    b^2 ≤ m * u^2 ∧ b ≤ m * u ∧ (1+ζ/8)*u^2 ≤ (1+ζ/4)*(b^2/m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have h₁ : b^2 ≤ m * u^2 := by
    rw [div_le_div_iff₀ hm₀ (by positivity)] at hlo
    linarith
  refine ⟨h₁, ?_, ?_⟩
  · have hl : b^2 ≤ ((m:ℝ)*u)^2 := by
      rw [mul_pow]
      exact h₁.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    nlinarith [mul_pos hm₀ hu]
  · have hu' : u^2 ≤ (1+ζ/16) * (b^2/m) := by
      rw [div_le_iff₀ (by positivity)] at hhi
      exact hhi.trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 1 + ζ/8)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

lemma mesh_range {p y : ℤ} {r : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hd : 0 < D)
    (he : D = 1+(A+L)/c) (hwidth : b^2 ≤ m * u^2)
    (hy : |(y:ℝ)-z| ≤ b^2) (hr : -L ≤ r)
    (hp : r + c * (|(p:ℝ)-y| / b^2) ≤ A) :
    |(p:ℝ)-z| ≤ ((m:ℝ)*D) * u^2 := by
  have ha : |(p:ℝ)-y| / b^2 ≤ (A+L)/c := by
    rw [le_div_iff₀' hc]
    linarith only [hr,hp]
  have h := (div_le_iff₀ (by positivity : 0 < b^2)).mp ha
  calc
    _ ≤ |(p:ℝ)-y| + |(y:ℝ)-z| := abs_sub_le _ _ _
    _ ≤ D*b^2 := by rw [he]; linarith only [h,hy]
    _ ≤ D*(m*u^2) := mul_le_mul_of_nonneg_left hwidth hd.le
    _ = _ := by ring

end TetrominoDeposition.Cell.PhysicalConfinement
