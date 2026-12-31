/-
Le Chen. Translate a central Gaussian interval at bounded likelihood cost. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureRampValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

/-- A cutoff in the unscaled segment increment. -/
def gate (T z : ℝ) := if |z| ≤ T then (1 : ℝ) else 0

lemma gate_meas (T : ℝ) : Measurable (gate T) :=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
    measurable_const measurable_const

lemma gate_mul (T z : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ gate T z * y ∧ gate T z * y ≤ y := by
  unfold gate
  split <;> simp [hy]

lemma delta_move (r : ℕ) (x : ℝ) (X : Profile ℝ) :
    deltaWalk r (shifted r x X) = deltaWalk r X + 2*r*x := by
  unfold deltaWalk shifted
  rw [overlap_symm (by simp : |(r:ℤ)| ≤ (r:ℤ)),
    overlap_symm (by simp : |-(r:ℤ)| ≤ (r:ℤ)), Int.cast_neg, Int.cast_natCast]
  ring

lemma gate_kernel {T z h d r x u : ℝ} (hd : 0 < d) (hr : 0 < r) (hx : |x| ≤ h)
    (hu : 0 ≤ u) :
    0 ≤ kernel (gate T (z - 2*r*x) * u) (z/d) (2*r/d) x ∧
    kernel (gate T (z - 2*r*x) * u) (z/d) (2*r/d) x ≤
      Real.exp ((T + 2*r*h)*h/d) * u := by
  unfold kernel gate
  split
  · rename_i hz
    rw [one_mul, mul_comm u]
    refine ⟨by positivity, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hu⟩
    have h : |z| ≤ T + 2*r*h := by
      have h₁ := abs_sub_le z (2*r*x) 0
      rw [sub_zero, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < 2*r)] at h₁
      exact h₁.trans (add_le_add hz (mul_le_mul_of_nonneg_left hx (by positivity)))
    have h₂ := (le_abs_self (z*x)).trans ((abs_mul _ _).le.trans
      (mul_le_mul h hx (abs_nonneg x) ((abs_nonneg _).trans h)))
    rw [div_mul_eq_mul_div]
    exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right h₂ hd.le)
  · simp [mul_nonneg (Real.exp_pos _).le hu]

variable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {r : ℕ}

/-- Apply walk_shift from package 1 to the test with the cutoff moved
back by 2rx. On the support of the moved cutoff the density is bounded
independently of the small second-difference step. -/
lemma gate_shift (hd : 0 < d) (hw : Gaussian.Walk ν d) (hr : 0 < r)
    {T h x L : ℝ} (hx : |x| ≤ h) {F : Profile ℝ → ℝ} (hm : Measurable F)
    (hf : ∀ X, 0 ≤ F X ∧ F X ≤ L) :
    (∫ X, gate T (deltaWalk r X) * F (shifted r x X) ∂ν) ≤
      Real.exp ((T + 2*r*h)*h/d) * ∫ X, F X ∂ν := by
  let G := fun X => gate T (deltaWalk r X - 2*r*x) * F X
  have ma : Measurable (deltaWalk r) :=
    (measurable_pi_apply (r : ℤ)).sub (measurable_pi_apply (-(r : ℤ)))
  have mg : Measurable G := ((gate_meas T).comp (ma.sub measurable_const)).mul hm
  have hi : Integrable F ν := (integrable_const L).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun X => by rw [Real.norm_eq_abs, abs_of_nonneg (hf X).1]; exact (hf X).2)
  have hj : Integrable (fun X => G (shifted r x X)) ν := by
    apply (integrable_const L).mono' (mg.comp (shifted_meas r x)).aestronglyMeasurable
    filter_upwards with X
    dsimp only [G, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (gate_mul _ _ (hf _).1).1]
    exact (gate_mul _ _ (hf _).1).2.trans (hf _).2
  have hk (X : Profile ℝ) := gate_kernel (T := T) (z := deltaWalk r X)
    (by exact_mod_cast hd : 0 < (d:ℝ)) (by exact_mod_cast hr : 0 < (r:ℝ)) hx (hf X).1
  let A := Real.exp ((T + 2*r*h)*h/d)
  have hq : Integrable (fun X => kernel (G X) (deltaWalk r X/d) (2*r/d) x) ν := by
    refine (hi.const_mul A).mono' ?_ ?_
    · unfold kernel
      fun_prop
    · filter_upwards with X
      rw [Real.norm_eq_abs, abs_of_nonneg (hk X).1]
      exact (hk X).2
  have he := walk_shift hd hw hr mg x hj hq
  refine le_trans (le_of_eq ?_) ((integral_mono hq (hi.const_mul A)
    (fun X => (hk X).2)).trans_eq (integral_const_mul _ _))
  rw [← he]
  simp only [G, delta_move, add_sub_cancel_right]

end TetrominoDeposition.Endgame.Curvature
