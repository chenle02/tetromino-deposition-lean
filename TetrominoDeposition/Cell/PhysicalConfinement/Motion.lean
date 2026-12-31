/-
Le Chen. From the two-cut modulus to motion inside one piece. Book, Chapter 16 (E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Control
public import TetrominoDeposition.Cell.PhysicalConfinement.Steps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

variable {n : Counts} {a : Bits} {w s t : Time} {z v b γ c A L ζ : ℝ}
  {x y q : ℤ} {cs : List ℤ} {m : ℕ}

lemma motion {d u h : ℝ} (hc : 0 < c) (hg : 0 < γ) (hb : 0 < b)
    (hL : 0 < L) (hA : 0 < A) (hu : -L ≤ u) (hh : 0 < h) (ht : h ≤ 2 / (m:ℝ))
    (hs : ((A + L)/c)*(2 / (m:ℝ)) ^ γ ≤ ζ)
    (hm : u + c * (d / (b^2 * h ^ γ)) ≤ A) :
    d ≤ ζ * b^2 := by
  have h₁ : d / (b^2 * h ^ γ) ≤ (A+L)/c := by
    rw [le_div_iff₀' hc]
    linarith only [hu,hm]
  have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le ht hg.le)
    (show 0 ≤ (A+L)/c by positivity)
  rw [div_le_iff₀ (by positivity),mul_left_comm] at h₁
  rw [mul_comm ζ]
  exact h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans hs) (sq_nonneg b))

lemma grid_age (ht : (t:ℝ) = m * (s:ℝ)) (i : ℕ) :
    modBackAge w t (gridTime w s i) = ((m:ℝ)-i) * (s:ℝ) := by
  unfold modBackAge
  rw [gridTime_real]
  push_cast
  rw [ht]
  ring

lemma time_fraction {l l' : ℝ} (hm : 0 < (m:ℝ)) (hs : 1 ≤ (s:ℝ))
    (ht : (t:ℝ) = m * (s:ℝ)) (h₁ : l ≤ l') (h₂ : l' ≤ l + s) :
    0 < (l'-l+1)/(t:ℝ) ∧ (l'-l+1)/(t:ℝ) ≤ 2 / (m:ℝ) := by
  rw [ht]
  have hp : 0 < (s:ℝ) := by linarith
  refine ⟨div_pos (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  linarith only [mul_le_mul_of_nonneg_right (show l'-l+1 ≤ 2*(s:ℝ) by linarith) hm.le]

end TetrominoDeposition.Cell.PhysicalConfinement
