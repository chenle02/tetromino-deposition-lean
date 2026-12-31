/-
Le Chen. The increment second moment bounds the loss from the central cutoff. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureGatedMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}
  {d : ℝ≥0} {r t : ℕ} {T h : ℝ}

lemma gate_loss {y z L : ℝ} (hT : 0 < T) (hy : 0 ≤ y) (hl : y ≤ L) :
    T^2 * y ≤ T^2 * (gate T z * y) + L*z^2 := by
  have hp := hy.trans hl
  unfold gate
  split
  · rw [one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · rename_i hn
    rw [zero_mul, mul_zero, zero_add, mul_comm (T^2)]
    exact mul_le_mul hl (by have := not_le.mp hn; nlinarith [sq_abs z]) (sq_nonneg _) hp

lemma cut_loss (hw : Gaussian.Walk ν d) (hc : MarkedClocks α P D.N D.A)
    (hh : 0 < h) (hT : 0 < T)
    (hb : 2 * D.B t ≤ ∫ w, changeAt D t r h w ∂P.prod ν)
    (he : 4*h*r^2*(d : ℝ) ≤ D.B t*T^2) :
    D.B t ≤ cutMean P ν D t r T 0 h := by
  have hi := center_int (ν := ν) hc t r h
  have hj := gated_int (ν := ν) hc t r T 0 h
  have hk : Integrable (squareInc (Ω := Ω) r) (P.prod ν) := (delta_second hw r).1.comp_snd P
  have h₁ := hi.const_mul (T^2)
  have h₂ := hj.const_mul (T^2)
  have h₃ := hk.const_mul (2*h*r)
  have hm : (∫ w, T^2 * changeAt D t r h w ∂P.prod ν) ≤
      ∫ w, T^2 * weightedChange D t r T 0 h w + 2*h*r * squareInc r w ∂P.prod ν := by
    apply integral_mono_ae h₁ (h₂.add h₃)
    filter_upwards [good_pair hc ν] with w hw'
    have hg := change_bounds (D := D) (t := t) (r := r) hw' h
    rw [abs_of_pos hh] at hg
    simpa only [weightedChange, move, shift_zero, Prod.mk.eta, squareInc, Pi.add_apply]
      using gate_loss (z := deltaWalk r w.2) hT hg.1 hg.2
  rw [integral_add h₂ h₃, integral_const_mul, integral_const_mul,
    integral_const_mul, square_mean P hw] at hm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hT)
  unfold cutMean
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg T),hm,he]

lemma ramp_response (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : MarkedClocks α P D.N D.A) (hl : LocalBounds P D ν)
    (hs : Scales D) (hr : 0 < r) (hh : 0 < h) (hT : 0 < T) (hp : 0 < D.B t)
    (hb : 2 * D.B t ≤ ∫ w, changeAt D t r h w ∂P.prod ν)
    (he : 4*h*r^2*(d : ℝ) ≤ D.B t*T^2) :
    D.B t / (2 * Real.exp ((T + 2*r*h)*h/d) * h^2) ≤ D.response P ν t := by
  have hi := (derivative_upper hd hw hc hs hl).1 t
  exact bend_detect hh hp (Real.exp_pos _) (hi.1.mono fun _ hx => hx.2) hi.2
    (cut_step hc) (fun _ hp' _ hx => cut_upper hd hw hc hl hr hp' hx)
    (cut_loss hw hc hh hT hb he)

end TetrominoDeposition.Endgame.Curvature
