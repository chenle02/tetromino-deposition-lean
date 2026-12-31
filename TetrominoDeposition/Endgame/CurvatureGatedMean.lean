/-
Le Chen. Integrate the restricted Gaussian shift on the product of clocks and walk. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureWeight

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}
  {d : ℝ≥0} {r t : ℕ} {T h : ℝ}

def weightedChange (D : LocalData Ω) (t r : ℕ) (T x p : ℝ) (w : Ω × Profile ℝ) :=
  gate T (deltaWalk r w.2) * changeAt D t r p (move r x w)

def cutMean (P : Measure Ω) (ν : Gaussian.Law) (D : LocalData Ω)
    (t r : ℕ) (T x p : ℝ) :=
  ∫ w, weightedChange D t r T x p w ∂P.prod ν

lemma gated_int (hc : MarkedClocks α P D.N D.A) (t r : ℕ) (T x p : ℝ) :
    Integrable (weightedChange D t r T x p) (P.prod ν) := by
  have hm : Measurable (deltaWalk r) :=
    (measurable_pi_apply (r : ℤ)).sub (measurable_pi_apply (-(r : ℤ)))
  refine (change_int hc t r p x).mono'
    ((((gate_meas T).comp hm).comp measurable_snd).mul
      ((change_meas hc t r p).comp (move_meas r x))).aestronglyMeasurable ?_
  filter_upwards [good_pair hc ν] with w hw
  have h := gate_mul T (deltaWalk r w.2)
    (change_bounds (D := D) (w := move r x w) (r := r) (t := t) hw p).1
  unfold weightedChange
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma cut_step (hc : MarkedClocks α P D.N D.A) (x p : ℝ) :
    cutMean P ν D t r T x (2*p) =
      cutMean P ν D t r T (x+p) p + 2 * cutMean P ν D t r T x p +
      cutMean P ν D t r T (x-p) p := by
  have hi (u : ℝ) := gated_int (ν := ν) hc t r T u p
  unfold cutMean
  rw [← integral_const_mul, ← integral_add (hi _) ((hi x).const_mul 2),
    ← integral_add ((hi _).fun_add ((hi x).const_mul 2)) (hi _)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [weightedChange, ramp_double]
  ring

lemma cut_upper (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : MarkedClocks α P D.N D.A) (hl : LocalBounds P D ν)
    (hr : 0 < r) {p x : ℝ} (hp : 0 < p) (hx : |x| ≤ h) :
    cutMean P ν D t r T x p ≤
      Real.exp ((T + 2*r*h)*h/d) * bend (D.slopeMean P ν t) p := by
  have hg := gated_int (ν := ν) hc t r T x p
  have hi := center_int (ν := ν) hc t r p
  have ha := Real.exp_pos ((T + 2*r*h)*h/d)
  have hm : (∫ w, changeAt D t r p w ∂P.prod ν) ≤ bend (D.slopeMean P ν t) p := by
    obtain ⟨N,hN⟩ := exists_cover hc t
    have hq := hN.tilt_int hc hw hl
    unfold bend LocalData.slopeMean
    rw [← integral_add (hq p) (hq (-p)), ← integral_const_mul,
      ← integral_sub ((hq p).fun_add (hq (-p))) ((hq 0).const_mul _)]
    exact integral_mono_ae hi (((hq p).fun_add (hq (-p))).sub ((hq 0).const_mul _))
      ((good_pair hc ν).mono fun _ hn => change_le hn hp.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm ha.le)
  unfold cutMean
  rw [integral_prod _ hg, integral_prod _ hi, ← integral_const_mul]
  apply integral_mono_ae hg.integral_prod_left (hi.integral_prod_left.const_mul _)
  filter_upwards [(depth_and_good (cell_inputs hc).1).2] with ω hn
  exact gate_shift hd hw hr hx ((change_meas hc t r p).comp
    (measurable_const (a := ω) |>.prodMk measurable_id))
    (fun X => change_bounds (D := D) (w := (ω,X)) (r := r) (t := t) hn p)

end TetrominoDeposition.Endgame.Curvature
