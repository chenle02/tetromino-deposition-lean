/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.SquareRootWindow
public import TetrominoDeposition.Cell.ScaleRatiosClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma ordered_time_scale (hP : P.Valid) (he : P.δ+P.ε ≤ P.τ)
    (hR : 1 ≤ R) (hb : R^P.τ ≤ 2) (hv : ConvexOn ℝ univ v)
    (hf : ∀ x, v (-x) = v x) (hw : |w| < a) (hr : 1 ≤ r)
    (hs : 1 ≤ s) (hst : s ≤ t) (hl : t ≤ R*s) :
    let S := heightScale P v a w
    (s/t)^((1:ℝ)/2)/2 ≤ S s r/S t r ∧ S s r/S t r ≤ 2*(s/t)^((1:ℝ)/2) := by
  intro S
  have hp := zero_lt_one.trans_le hs
  have ht := hp.trans_le hst
  have hu : 1 ≤ R*(s/t) := by rw [← mul_div_assoc,one_le_div ht]; exact hl
  have h := period_window_factor hP he hR hb (div_pos hp ht) hu
  have h' := envelope_ratios hP hv hf hw hs hr hst
  exact ⟨h.1.trans h'.1,h'.2.1.trans h.2⟩

lemma window_time (ht : 1 ≤ T) (hR : 2 ≤ R)
    (hb : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T)) : 1 ≤ s := by
  have h₁ : R ≤ T := hb.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le ht (show (1:ℝ)/2000 ≤ 1 by norm_num))
  exact ((one_le_div (by linarith : 0 < R)).mpr h₁).trans hs.1

lemma window_scale (hP : P.Valid) (he : P.δ+P.ε ≤ P.τ)
    (hR : 2 ≤ R) (hb : R^P.τ ≤ 2) (hv : ConvexOn ℝ univ v)
    (hf : ∀ x, v (-x) = v x) (hw : |w| < a) (hr : 1 ≤ r)
    (ht : 1 ≤ T) (hT : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T)) :
    let S := heightScale P v a w
    1 ≤ s ∧ (s/T)^((1:ℝ)/2)/2 ≤ S s r/S T r ∧ S s r/S T r ≤ 2*(s/T)^((1:ℝ)/2) := by
  intro S
  have hu := window_time ht hR hT hs
  have hp := zero_lt_one.trans_le ht
  have hq := zero_lt_one.trans_le hu
  have hh : ∀ {s t : ℝ}, 1 ≤ s → s ≤ t → t ≤ R*s →
      (s/t)^((1:ℝ)/2)/2 ≤ S s r/S t r ∧ S s r/S t r ≤ 2*(s/t)^((1:ℝ)/2) :=
    fun p q d => ordered_time_scale hP he (by linarith) hb hv hf hw hr p q d
  refine ⟨hu,?_⟩
  rcases le_total s T with h|h
  · exact hh hu h (by rw [mul_comm]; exact (div_le_iff₀ (by linarith : 0 < R)).mp hs.1)
  have hi := hh ht h (hs.2.trans (mul_le_mul_of_nonneg_right hR hp.le))
  have hd : 0 < S T r/S s r := div_pos
    (zero_lt_one.trans_le (scale_solution hP hv hf hw ht hr).1)
    (zero_lt_one.trans_le (scale_solution hP hv hf hw hu hr).1)
  simpa only [inv_div] using flip_half (div_pos hp hq) hd hi.1 hi.2

end Chord

end TetrominoDeposition.Cell
