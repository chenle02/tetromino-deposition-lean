/-
Le Chen. Add the errors on one common energy scale. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionScales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

def total (C : ℝ) := C+C+C+2*(8+C)+(800*C^2+48*C+96*(C+1))

def omitted (C R S π : ℝ) := 2*(8+C)*R^(-(4000:ℝ))*S^2*π

lemma budget {A R π S S₁ C c : ℝ} {j n : ℕ}
    (ha : 1 ≤ A) (hr : A ≤ R) (hp : 0 < π) (hs : 0 < S)
    (hc : 1 ≤ c) (hC : c ≤ C) (hn : (j:ℝ)*n ≤ R) (hb : (j:ℝ)*n*S₁^2 ≤ 4*S^2) :
    c*R^(-(3999:ℝ))*S^2*π + c*A^(-(290:ℝ))*S^2*π + c*R^(-(4999:ℝ))*S^2*π +
      (j:ℝ)*n*omitted C R S π +
      (200*C^2*A^(-(10:ℝ))*S₁^2*π*j*n +
        48*C*R^(-(7988:ℝ))*S^2*π + 96*(C+1)*R^(-(9988:ℝ))*S^2*π) ≤
    total C * A^(-(10:ℝ))*π*S^2 := by
  have hC' := hc.trans hC
  have hR := ha.trans hr
  let E := A^(-(10:ℝ))*S^2*π
  have h (x : ℝ) (hx : x ≤ -10) (t : ℝ) (ht : 0 ≤ t) :
      t*R^x*S^2*π ≤ t*E := by
    unfold E
    rw [← mul_assoc,← mul_assoc]
    gcongr
    exact decay ha hr hx
  have h₁ : c*A^(-(290:ℝ))*S^2*π ≤ c*E := by
    unfold E
    rw [← mul_assoc,← mul_assoc]
    gcongr; norm_num
  have h₂ : (j:ℝ)*n*omitted C R S π ≤ 2*(8+C)*E := by
    unfold omitted
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    rw [show R * (2*(8+C)*R^(-(4000:ℝ))*S^2*π) =
        2*(8+C)*(R*R^(-(4000:ℝ)))*S^2*π by ring,power_mul hR]
    exact h _ (by norm_num) _ (by positivity)
  have h₃ : 200*C^2*A^(-(10:ℝ))*S₁^2*π*j*n ≤ 800*C^2*E := by
    unfold E
    convert mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 200*C^2*A^(-(10:ℝ))*π by positivity) using 1 <;> ring
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (h (-3999) (by norm_num) c (by positivity)) h₁)
    (h (-4999) (by norm_num) c (by positivity))) h₂)
    (add_le_add (add_le_add h₃ (h (-7988) (by norm_num) _ (by positivity)))
      (h (-9988) (by norm_num) _ (by positivity)))).trans ?_
  rw [show total C * A^(-(10:ℝ))*π*S^2 = total C * E by unfold E; ring]
  unfold total
  linarith [mul_le_mul_of_nonneg_right hC (show 0 ≤ E by unfold E; positivity)]

end StripDivision

end TetrominoDeposition.Cell
