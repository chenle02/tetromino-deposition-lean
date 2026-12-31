/- Le Chen. The same coercive upper bound will be used on both spaces. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Interfaces

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
namespace TetrominoDeposition.Goe.Geo.Tilt

lemma complete {c : ℝ} (hc : 0 < c) (A M x y : ℝ) :
    A + M * |y| - c * (x-y)^2 ≤ A + M^2 / c + c * x^2 - c/4 * y^2 := by
  have e : M * |y| ≤ M^2/c + c/4*y^2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hc]
    nlinarith only [sq_nonneg (2*M - c*|y|), show (c * |y|)^2 = c^2*y^2 by rw [mul_pow,sq_abs]]
  have g := mul_nonneg hc.le (sq_nonneg (2*x-y))
  linarith only [e,g]

lemma locate {a b c y : ℝ} (hc : 0 < c) (h : a ≤ b - c/4*y^2) :
    |y| ≤ Real.sqrt (4 * (b - a) / c) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, le_div_iff₀ hc]
  linarith

lemma attained {f : ℝ → ℝ} (hf : Continuous f) {A M x c : ℝ} (hc : 0 < c)
    (h : ∀ y, f y ≤ A + M*|y| - c*(x-y)^2) :
    ∃ y, ∀ z, f z ≤ f y := by
  let R := Real.sqrt (4 * (A + M^2/c + c*x^2 - f 0) / c)
  have m : (0:ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr (Real.sqrt_nonneg _),Real.sqrt_nonneg _⟩
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn ⟨0,m⟩ hf.continuousOn
  refine ⟨y, fun z => ?_⟩
  rcases le_total (f 0) (f z) with e|e
  · exact hy (abs_le.mp (locate hc (e.trans ((h z).trans (complete hc _ _ _ _)))))
  · exact e.trans (hy m)

end TetrominoDeposition.Goe.Geo.Tilt
