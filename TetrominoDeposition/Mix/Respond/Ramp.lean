/-
Le Chen. L:mix-curvature: a second difference of the ramp is a lower
bound for the response. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Respond.Fixed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Respond

open Graphical (Profile)
open Endgame (deltaWalk)
open Endgame.Curvature

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Age Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {r : ℕ} {ω : Ω} {T h : ℝ}

omit [MeasurableSpace Ω] in
lemma ramp_cap (hn : D.Good ω) (X : Profile ℝ) (p : ℝ) :
    D.top ω (shifted r p X) ≤ D.top ω X + |p| * r := by
  apply compare_heights hn
  intro i _
  exact add_le_add le_rfl ((le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (clamp_bound r i.1) (abs_nonneg p))))

omit [MeasurableSpace Ω] in
lemma ramp_comp (hn : D.Good ω) (X : Profile ℝ) {p : ℝ} (hp : 0 ≤ p) :
    D.top ω (shifted r p X) + D.top ω (shifted r (-p) X) ≤
      D.top ω (fun i => X i + p*i) + D.top ω (fun i => X i + (-p)*i) := by
  obtain ⟨u,hu,eu⟩ := (hn.1 (shifted r p X)).1
  obtain ⟨v,hv,ev⟩ := (hn.1 (shifted r (-p) X)).1
  have hit (q : ℝ) (w : ℤ × ℝ) (hw : w ∈ D.offers ω) :
      X w.1 + q*w.1 + w.2 ≤ D.top ω (fun i => X i + q*i) :=
    (hn.1 _).2 (mem_image_of_mem _ hw)
  have h := mul_le_mul_of_nonneg_left (clamp_pair r u.1 v.1) hp
  unfold offer shifted at eu ev
  unfold shifted
  rcases le_total (v.1:ℝ) u.1 with hi | hi
  · rw [abs_of_nonneg (sub_nonneg.mpr hi)] at h
    linarith only [eu,ev,h,hit p u hu,hit (-p) v hv]
  · rw [abs_of_nonpos (sub_nonpos.mpr hi)] at h
    linarith only [eu,ev,h,hit (-p) u hu,hit p v hv]

omit [MeasurableSpace Ω] in
lemma ramp_min (hn : D.Good ω) (X : Profile ℝ) (p : ℝ) :
    2 * D.top ω X ≤
      D.top ω (shifted r p X) + D.top ω (shifted r (-p) X) := by
  obtain ⟨u,hu,eu⟩ := (hn.1 X).1
  have h (q : ℝ) := (hn.1 (shifted r q X)).2 (mem_image_of_mem _ hu)
  have hl := h p
  have hr := h (-p)
  unfold offer at eu hl hr
  unfold shifted at hl hr ⊢
  linarith only [eu,hl,hr]

def rampValue (D : Age Ω) (r : ℕ) (w : Ω × Profile ℝ) (x : ℝ) :=
  D.top w.1 (shifted r x w.2) - D.mean

def changeAt (D : Age Ω) (r : ℕ) (p : ℝ) (w : Ω × Profile ℝ) :=
  bend (rampValue D r w) p

omit [MeasurableSpace Ω] in
lemma move_change (D : Age Ω) (r : ℕ) (x p : ℝ) (w : Ω × Profile ℝ) :
    changeAt D r p (move r x w) =
      rampValue D r w (x+p) + rampValue D r w (x-p) - 2 * rampValue D r w x := by
  simp only [changeAt, bend, move, rampValue, shift_add, sub_eq_add_neg, add_zero]

lemma ramp_double (D : Age Ω) (r : ℕ) (x p : ℝ) (w : Ω × Profile ℝ) :
    changeAt D r (2*p) (move r x w) =
      changeAt D r p (move r (x+p) w) + 2 * changeAt D r p (move r x w) +
      changeAt D r p (move r (x-p) w) := by
  simp only [move_change, add_sub_cancel_right, sub_add_cancel,
    show x+p+p = x+2*p by ring, show x-p-p = x-2*p by ring]
  ring

lemma change_bounds {w : Ω × Profile ℝ} (hn : D.Good w.1) (p : ℝ) :
    0 ≤ changeAt D r p w ∧ changeAt D r p w ≤ 2 * |p| * r := by
  simp only [changeAt, bend, rampValue, shift_zero]
  have h (q : ℝ) := ramp_cap (r := r) hn w.2 q
  have hm := h (-p)
  rw [abs_neg] at hm
  constructor
  · linarith only [ramp_min (r := r) hn w.2 p]
  · linarith only [h p,hm]

lemma change_le {w : Ω × Profile ℝ} (hn : D.Good w.1) {p : ℝ} (hp : 0 ≤ p) :
    changeAt D r p w ≤
      D.tilt p w + D.tilt (-p) w - 2 * D.tilt 0 w := by
  simp only [changeAt, bend, rampValue, shift_zero, Age.tilt, zero_mul, add_zero]
  linarith only [ramp_comp (r := r) hn w.2 hp]

omit [IsProbabilityMeasure P] in
lemma ramp_meas (hc : D.Fit P) (r : ℕ) (x : ℝ) :
    Measurable (fun w => rampValue D r w x) :=
  (hc.moved_meas (shifted_meas r x)).sub measurable_const

lemma change_meas (hc : D.Fit P) (r : ℕ) (p : ℝ) :
    Measurable (changeAt D r p) :=
  ((ramp_meas hc r p).add (ramp_meas hc r (-p))).sub
    (measurable_const.mul (ramp_meas hc r 0))

lemma change_int (hc : D.Fit P) (r : ℕ) (p x : ℝ) :
    Integrable (fun w => changeAt D r p (move r x w)) (P.prod ν) := by
  refine (integrable_const (2 * |p| * (r:ℝ))).mono'
    ((change_meas hc r p).comp (move_meas r x)).aestronglyMeasurable ?_
  filter_upwards [hc.good_pair ν] with w hw
  have h := change_bounds (r := r) (D := D) (w := move r x w) hw p
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma center_int (hc : D.Fit P) (r : ℕ) (p : ℝ) :
    Integrable (changeAt D r p) (P.prod ν) := by
  simpa [move, Function.comp_def] using (change_int (ν := ν) hc r p 0)

def weightedChange (D : Age Ω) (r : ℕ) (T x p : ℝ) (w : Ω × Profile ℝ) :=
  gate T (deltaWalk r w.2) * changeAt D r p (move r x w)

def cutMean (P : Measure Ω) (ν : Gaussian.Law) (D : Age Ω)
    (r : ℕ) (T x p : ℝ) :=
  ∫ w, weightedChange D r T x p w ∂P.prod ν

lemma gated_int (hc : D.Fit P) (r : ℕ) (T x p : ℝ) :
    Integrable (weightedChange D r T x p) (P.prod ν) := by
  have hm : Measurable (deltaWalk r) :=
    (measurable_pi_apply (r : ℤ)).sub (measurable_pi_apply (-(r : ℤ)))
  refine (change_int hc r p x).mono'
    ((((gate_meas T).comp hm).comp measurable_snd).mul
      ((change_meas hc r p).comp (move_meas r x))).aestronglyMeasurable ?_
  filter_upwards [hc.good_pair ν] with w hw
  have h := gate_mul T (deltaWalk r w.2)
    (change_bounds (D := D) (w := move r x w) (r := r) hw p).1
  unfold weightedChange
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma cut_step (hc : D.Fit P) (x p : ℝ) :
    cutMean P ν D r T x (2*p) =
      cutMean P ν D r T (x+p) p + 2 * cutMean P ν D r T x p +
      cutMean P ν D r T (x-p) p := by
  have hi (u : ℝ) := gated_int (ν := ν) hc r T u p
  unfold cutMean
  rw [← integral_const_mul, ← integral_add (hi _) ((hi x).const_mul 2),
    ← integral_add ((hi _).fun_add ((hi x).const_mul 2)) (hi _)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [weightedChange, ramp_double]
  ring

lemma cut_upper (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : D.Fit P) (hl : MemLp D.gain 2 (P.prod ν))
    (hr : 0 < r) {p x : ℝ} (hp : 0 < p) (hx : |x| ≤ h) :
    cutMean P ν D r T x p ≤
      Real.exp ((T + 2*r*h)*h/d) * bend (D.slopeMean P ν) p := by
  have hg := gated_int (ν := ν) hc r T x p
  have hi := center_int (ν := ν) hc r p
  have ha := Real.exp_pos ((T + 2*r*h)*h/d)
  have hm : (∫ w, changeAt D r p w ∂P.prod ν) ≤ bend (D.slopeMean P ν) p := by
    obtain ⟨N,hN⟩ := hc.reach
    have hq := hN.tilt_int hc hw hl
    unfold bend Age.slopeMean
    rw [← integral_add (hq p) (hq (-p)), ← integral_const_mul,
      ← integral_sub ((hq p).fun_add (hq (-p))) ((hq 0).const_mul _)]
    exact integral_mono_ae hi (((hq p).fun_add (hq (-p))).sub ((hq 0).const_mul _))
      ((hc.good_pair ν).mono fun _ hn => change_le hn hp.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm ha.le)
  unfold cutMean
  rw [integral_prod _ hg, integral_prod _ hi, ← integral_const_mul]
  apply integral_mono_ae hg.integral_prod_left (hi.integral_prod_left.const_mul _)
  filter_upwards [hc.good] with ω hn
  exact gate_shift hd hw hr hx ((change_meas hc r p).comp
    (measurable_const (a := ω) |>.prodMk measurable_id))
    (fun X => change_bounds (D := D) (w := (ω,X)) (r := r) hn p)

lemma cut_loss (hw : Gaussian.Walk ν d) (hc : D.Fit P)
    (hh : 0 < h) (hT : 0 < T)
    (hb : 2 * D.b ≤ ∫ w, changeAt D r h w ∂P.prod ν)
    (he : 4*h*r^2*(d : ℝ) ≤ D.b*T^2) :
    D.b ≤ cutMean P ν D r T 0 h := by
  have hi := center_int (ν := ν) hc r h
  have hj := gated_int (ν := ν) hc r T 0 h
  have hk : Integrable (squareInc (Ω := Ω) r) (P.prod ν) := (delta_second hw r).1.comp_snd P
  have h₁ := hi.const_mul (T^2)
  have h₂ := hj.const_mul (T^2)
  have h₃ := hk.const_mul (2*h*r)
  have hm : (∫ w, T^2 * changeAt D r h w ∂P.prod ν) ≤
      ∫ w, T^2 * weightedChange D r T 0 h w + 2*h*r * squareInc r w ∂P.prod ν := by
    apply integral_mono_ae h₁ (h₂.add h₃)
    filter_upwards [hc.good_pair ν] with w hw'
    have hg := change_bounds (D := D) (r := r) hw' h
    rw [abs_of_pos hh] at hg
    simpa only [weightedChange, move, shift_zero, Prod.mk.eta, squareInc, Pi.add_apply]
      using gate_loss (z := deltaWalk r w.2) hT hg.1 hg.2
  rw [integral_add h₂ h₃, integral_const_mul, integral_const_mul,
    integral_const_mul, square_mean P hw] at hm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hT)
  unfold cutMean
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg T),hm,he]

lemma ramp_response (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : D.Fit P) (hl : MemLp D.gain 2 (P.prod ν))
    (hr : 0 < r) (hh : 0 < h) (hT : 0 < T) (hp : 0 < D.b)
    (hb : 2 * D.b ≤ ∫ w, changeAt D r h w ∂P.prod ν)
    (he : 4*h*r^2*(d : ℝ) ≤ D.b*T^2) :
    D.b / (2 * Real.exp ((T + 2*r*h)*h/d) * h^2) ≤ D.response P ν := by
  obtain ⟨N,hN⟩ := hc.reach
  have hi := hN.mean_deriv hc hw hd hl
  exact bend_detect hh hp (Real.exp_pos _) (hi.1.mono fun _ hx => hx.2) hi.2.1
    (cut_step hc) (fun _ hp' _ hx => cut_upper hd hw hc hl hr hp' hx)
    (cut_loss hw hc hh hT hb he)

end TetrominoDeposition.Mix.Respond
