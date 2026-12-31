/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.RelevantHeight

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma coarse_ratios (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (ht : s ≤ t) :
    let S := heightScale P v a w
    S s r ≤ S t r ∧ s*S t r ≤ t*S s r := by
  intro S
  have h := envelope_ratios hP hv he hw hs hr ht
  have hp := zero_lt_one.trans_le hs
  have ht' := hp.trans_le ht
  have hx := div_pos hp ht'
  have hu := (div_le_one ht').mpr ht
  have hl : s/t ≤ S s r/S t r :=
    (show s/t ≤ (s/t)^((1:ℝ)/2+P.δ+P.ε) by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hx hu hP.room).trans h.1
  have hh : S s r/S t r ≤ 1 :=
    h.2.1.trans (Real.rpow_le_one hx.le hu (by linarith [hP.hε,hP.room]))
  have h₁ : 0 < S t r := zero_lt_one.trans_le (scale_solution hP hv he hw (hs.trans ht) hr).1
  exact ⟨(div_le_one h₁).mp hh,((div_le_div_iff₀ ht' h₁).mp hl).trans_eq (mul_comm _ _)⟩

lemma coarse_window (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a)
    (ht : 1 ≤ T) (hr : 1 ≤ r) (hR : 2 ≤ R)
    (hb : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T)) :
    let S := heightScale P v a w
    S T r ≤ R*S s r ∧ S s r ≤ 2*S T r := by
  intro S
  have hu := window_time ht hR hb hs
  have hp := zero_lt_one.trans_le ht
  have hq := zero_lt_one.trans_le hu
  have h₁ : 0 < S T r := zero_lt_one.trans_le (scale_solution hP hv he hw ht hr).1
  have h₂ : 0 < S s r := zero_lt_one.trans_le (scale_solution hP hv he hw hu hr).1
  rcases le_total s T with hl|hl
  · obtain ⟨h,k⟩ := coarse_ratios hP hv he hw hu hr hl
    have hm := (div_le_iff₀ (by linarith : 0 < R)).mp hs.1
    refine ⟨(mul_le_mul_iff_right₀ hq).mp ?_,h.trans (by linarith)⟩
    exact k.trans ((mul_le_mul_of_nonneg_right hm h₂.le).trans_eq (mul_assoc _ _ _))
  obtain ⟨h,k⟩ := coarse_ratios hP hv he hw ht hr hl
  refine ⟨h.trans (le_mul_of_one_le_left h₂.le (by linarith)),(mul_le_mul_iff_right₀ hp).mp ?_⟩
  linarith only [k,mul_le_mul_of_nonneg_right hs.2 h₁.le]

end Chord

end TetrominoDeposition.Cell
