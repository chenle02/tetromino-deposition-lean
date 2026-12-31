/-
Le Chen. Remove the linear and quadratic terms on each short step,
compare with a cubic, and let the step tolerance decrease to zero.
-/
module

public import TetrominoDeposition.Later.ExitUp.Steps.Mesh
public import TetrominoDeposition.Later.ExitUp.Curvature.Numbers

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Later.Crossover.Parts.Curvature

open Graphical (Time)

def residual (F : Time → ℝ) (t : Time) : ℝ := F t - t - exitSlope * (t : ℝ)^2

def major (η : ℝ) (t : Time) : ℝ :=
  32 / 3 * (t : ℝ)^3 + (1 + exitSlope) * η * t

lemma one_step {F D : Time → ℝ} {η : ℝ} {s d : Time}
    (hs : |D s - 1 - 2 * exitSlope * s| ≤ 32 * (s : ℝ)^2)
    (hd : (d : ℝ) ≤ η) (he : |F (s+d) - F s - (d : ℝ) * D s| ≤ η * d) :
    |residual F (s+d) - residual F s| ≤ major η (s+d) - major η s := by
  have u := mul_le_mul_of_nonneg_left hs d.coe_nonneg
  rw [← abs_of_nonneg d.coe_nonneg, ← abs_mul, abs_of_nonneg d.coe_nonneg] at u
  have e : residual F (s+d) - residual F s =
      (F (s+d) - F s - (d : ℝ) * D s) +
      (d : ℝ) * (D s - 1 - 2 * exitSlope * s) - exitSlope * (d : ℝ)^2 := by
    simp only [residual, NNReal.coe_add]
    ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add he u))
    (abs_of_nonneg (mul_nonneg slope_pos.le (sq_nonneg _))).le).trans ?_)
  simp only [major, NNReal.coe_add]
  have quad := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd d.coe_nonneg)
    slope_pos.le
  linarith only [quad, mul_nonneg s.coe_nonneg (sq_nonneg (d : ℝ)),
    pow_nonneg d.coe_nonneg 3]

theorem cubic {F D : Time → ℝ} (h : VarianceExpansion F D) (hr : InitialRate D)
    {s t : Time} (hst : s ≤ t) (ht : t ≤ exitWindow) :
    |residual F t - residual F s| ≤ 32/3 * ((t : ℝ)^3 - (s : ℝ)^3) := by
  have cont : Continuous (fun η => major η t - major η s) := by
    unfold major
    fun_prop
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  suffices |residual F t - residual F s| ≤ major 0 t - major 0 s by
    simpa [major, mul_sub] using this
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨δ,hδ,step⟩ := h.2 η hη
  refine Steps.mesh_compare _ _ (lt_min hδ hη) ?_ hst ht
  intro u d hd hdδ hu
  exact one_step (hr u ⟨bot_le, (show u ≤ u+d from le_self_add).trans hu⟩)
    (hdδ.trans (min_le_right _ _)) (step u d hd (hdδ.trans (min_le_left _ _)) hu)

lemma single {F D : Time → ℝ} (h : VarianceExpansion F D) (hr : InitialRate D)
    {s : Time} (hs : s ≤ exitWindow) : |residual F s| ≤ 32/3 * (s : ℝ)^3 := by
  have z : residual F 0 = 0 := by simp [residual, h.1]
  simpa [z] using cubic h hr (show 0 ≤ s from bot_le) hs

/-- For the quotient, the cubic comparison costs at most (128/3)t
per unit time between s and t. -/
lemma strict_aux {s t x y : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1/400)
    (hx : |x| ≤ 32/3 * s^3) (hxy : |y-x| ≤ 32/3 * (t^3-s^3)) :
    x*t < exitSlope * s*t*(t-s) + y*s := by
  have h : 0 < t-s := sub_pos.mpr hst
  have lt : 32/3 * (t^2 + s*t + 2*s^2) < exitSlope*t := by
    have ht' := hs.trans hst
    have slack : 128/3 * t < exitSlope := by linarith only [slope_lower, ht]
    nlinarith only [mul_lt_mul_of_pos_right slack ht',
      mul_lt_mul_of_pos_right hst hs, mul_lt_mul_of_pos_right hst ht']
  have hx' := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 h.le
  have hy' := mul_le_mul_of_nonneg_right (abs_le.mp hxy).1 hs.le
  linarith only [hx', hy', mul_lt_mul_of_pos_right lt (mul_pos hs h)]

end TetrominoDeposition.Later.Crossover.Parts.Curvature
