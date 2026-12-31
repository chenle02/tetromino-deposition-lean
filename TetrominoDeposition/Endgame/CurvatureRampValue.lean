/-
Le Chen. The symmetric second difference on a deterministic interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureRampBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} {D : LocalData Ω} {t r : ℕ}

def move (r : ℕ) (x : ℝ) (w : Ω × Profile ℝ) := (w.1, shifted r x w.2)

def rampValue (D : LocalData Ω) (t r : ℕ) (w : Ω × Profile ℝ) (x : ℝ) :=
  height (D.N w.1) (D.A w.1) t 0 (shifted r x w.2) - (t : ℝ)*D.v

def changeAt (D : LocalData Ω) (t r : ℕ) (p : ℝ) (w : Ω × Profile ℝ) :=
  bend (rampValue D t r w) p

lemma move_change (D : LocalData Ω) (t r : ℕ) (x p : ℝ) (w : Ω × Profile ℝ) :
    changeAt D t r p (move r x w) =
      rampValue D t r w (x+p) + rampValue D t r w (x-p) - 2 * rampValue D t r w x := by
  simp only [changeAt, bend, move, rampValue, shift_add, sub_eq_add_neg, add_zero]

lemma ramp_double (D : LocalData Ω) (t r : ℕ) (x p : ℝ) (w : Ω × Profile ℝ) :
    changeAt D t r (2*p) (move r x w) =
      changeAt D t r p (move r (x+p) w) + 2 * changeAt D t r p (move r x w) +
      changeAt D t r p (move r (x-p) w) := by
  simp only [move_change, add_sub_cancel_right, sub_add_cancel,
    show x+p+p = x+2*p by ring, show x-p-p = x-2*p by ring]
  ring

lemma change_bounds {w : Ω × Profile ℝ} (hn : good (D.N w.1)) (p : ℝ) :
    0 ≤ changeAt D t r p w ∧ changeAt D t r p w ≤ 2 * |p| * r := by
  simp only [changeAt, bend, rampValue, shift_zero]
  have h (q : ℝ) := ramp_cap (s := t) (b := D.A w.1) (r := r) hn w.2 q
  have hm := h (-p)
  rw [abs_neg] at hm
  constructor
  · linarith only [ramp_min (s := t) (b := D.A w.1) (r := r) hn w.2 p]
  · linarith only [h p,hm]

lemma change_le {w : Ω × Profile ℝ} (hn : good (D.N w.1)) {p : ℝ} (hp : 0 ≤ p) :
    changeAt D t r p w ≤
      D.tiltValue t p w + D.tiltValue t (-p) w - 2 * D.tiltValue t 0 w := by
  simp only [changeAt, bend, rampValue, shift_zero, LocalData.tiltValue, zero_mul, add_zero]
  linarith only [ramp_comp (s := t) (b := D.A w.1) (r := r) hn w.2 hp]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}

lemma move_meas (r : ℕ) (x : ℝ) : Measurable (move (Ω := Ω) r x) :=
  measurable_fst.prodMk ((shifted_meas r x).comp measurable_snd)

omit [IsProbabilityMeasure P] in
lemma ramp_meas (hc : MarkedClocks α P D.N D.A) (t r : ℕ) (x : ℝ) :
    Measurable (fun w => rampValue D t r w x) :=
  (height_meas (hc.1.1.comp measurable_fst) (hc.2.1.comp measurable_fst)
    ((shifted_meas r x).comp measurable_snd) t 0).sub measurable_const

omit [IsProbabilityMeasure P] in
lemma change_meas (hc : MarkedClocks α P D.N D.A) (t r : ℕ) (p : ℝ) :
    Measurable (changeAt D t r p) :=
  ((ramp_meas hc t r p).add (ramp_meas hc t r (-p))).sub
    (measurable_const.mul (ramp_meas hc t r 0))

lemma change_int (hc : MarkedClocks α P D.N D.A) (t r : ℕ) (p x : ℝ) :
    Integrable (fun w => changeAt D t r p (move r x w)) (P.prod ν) := by
  refine (integrable_const (2 * |p| * (r:ℝ))).mono'
    ((change_meas hc t r p).comp (move_meas r x)).aestronglyMeasurable ?_
  filter_upwards [good_pair hc ν] with w hw
  have h := change_bounds (t := t) (r := r) (D := D) (w := move r x w) hw p
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma center_int (hc : MarkedClocks α P D.N D.A) (t r : ℕ) (p : ℝ) :
    Integrable (changeAt D t r p) (P.prod ν) := by
  simpa [move, Function.comp_def] using (change_int (ν := ν) hc t r p 0)

end TetrominoDeposition.Endgame.Curvature
