/-
Le Chen. L:mix-curvature: the covariance changes little when the radius
doubles. The gain is replaced by the clipped gain from the starts within the radius. Book,
Chapter 19.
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
  {D : Age Ω} {ω : Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {r k : ℕ}

def innerGain (D : Age Ω) (r : ℕ) (w : Ω × Profile ℝ) :=
  D.near r w.1 w.2 - D.mean - w.2 0

def clip (D : Age Ω) (r : ℕ) (w : Ω × Profile ℝ) :=
  max (innerGain D r w) (-(D.b * (r / D.b^2)))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma inner_le (h : D.Fit P) (r : ℕ) :
    ∀ᵐ w ∂P.prod ν, innerGain D r w ≤ D.gain w ∧
      (w ∉ D.far r → innerGain D r w = D.gain w) := by
  filter_upwards [h.good_pair ν] with w hw
  constructor
  · exact sub_le_sub_right (sub_le_sub_right
      (near_le hw r _) _) _
  · intro hn
    unfold innerGain Age.gain
    rw [near_eq hw hn]

lemma clip_scale {B a M A H : ℝ} (hB : 0 < B) (ha : 0 < a) :
    4 / (B*a)^(2*M) * (A*B^(2*M+2)) + H*a^(-(2*M+2)) * (4*(B*a)^2) =
      4*(A+H) * (B*a^(-M))^2 := by
  rw [Real.mul_rpow hB.le ha.le, Real.rpow_add hB, Real.rpow_neg ha.le,
    Real.rpow_add ha, Real.rpow_two, Real.rpow_two, Real.rpow_neg ha.le,
    mul_comm (2 : ℝ) M, Real.rpow_mul ha.le, Real.rpow_two]
  field_simp

omit [IsProbabilityMeasure P] in
lemma inner_meas (h : D.Fit P) (r : ℕ) : Measurable (innerGain D r) :=
  ((h.near_meas r).sub measurable_const).sub measurable_snd.eval

omit [IsProbabilityMeasure P] in
lemma clip_meas (h : D.Fit P) (r : ℕ) : Measurable (clip D r) :=
  (inner_meas h r).max measurable_const

/-- The clipped gain is close to the gain in second moment. A bounds one moment of the gain and H
the probability that a start is far. -/
lemma clip_error (h : D.Fit P) (hb : 1 ≤ D.b) {A H M : ℝ} (hM : 0 < M)
    (hg : Endgame.Moment (P.prod ν) D.gain (2*M+2) A D.b)
    (he : ∀ r : ℕ, D.b^2 ≤ r →
      (P.prod ν).real (D.far r) ≤ H * ((r:ℝ) / D.b^2)^(-(2*M+2))) (hr : D.b^2 ≤ (r:ℝ)) :
    Second (P.prod ν) (D.gain - clip D r) (4*(A+H)) (D.b * ((r : ℝ) / D.b^2)^(-M)) := by
  have hB' := zero_lt_one.trans_le hb
  have hw : 0 < D.b^2 := sq_pos_of_pos hB'
  have ha : 1 ≤ (r : ℝ) / D.b^2 := (one_le_div hw).mpr hr
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨hint, hcost⟩ := clip_integral (by positivity : 0 < 2*M)
    (mul_pos hB' ha') hg.1 (inner_meas h r).aemeasurable hg.2.1 (inner_le h r)
  refine ⟨(memLp_two_iff_integrable_sq
    (h.gain_meas.sub (clip_meas h r)).aestronglyMeasurable).mpr hint, ?_⟩
  exact hcost.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hg.2.2 (by positivity))
    (mul_le_mul_of_nonneg_right (he r hr) (by positivity))).trans_eq (clip_scale hB' ha'))

omit [IsProbabilityMeasure P] in
lemma near_section (hc : D.Fit P) (r : ℕ) :
    Measurable (fun X : Profile ℝ => D.near r ω X) :=
  (hc.near_meas r).comp (measurable_const.prodMk measurable_id)

omit [IsProbabilityMeasure P] in
lemma clip_section (hc : D.Fit P) (r : ℕ) :
    Measurable (fun X : Profile ℝ => clip D r (ω,X)) :=
  (((near_section hc r).sub measurable_const).sub
    (measurable_pi_apply 0)).max measurable_const

omit [MeasurableSpace Ω] in
lemma clip_tilt (hn : D.Good ω) (hk : r ≤ k) (p : ℝ) (X : Profile ℝ) :
    clip D r (ω,shifted k p X) = clip D r (ω,shifted r p X) := by
  have he : D.near r ω (shifted k p X) =
      D.near r ω (shifted r p X) := by
    refine (hn.2 r _).unique ?_
    convert hn.2 r (shifted r p X) using 1
    apply Set.image_congr
    intro q hq
    have hi := hq.2
    unfold offer
    rw [shifted, shifted, overlap_symm hi, overlap_symm (hi.trans (by exact_mod_cast hk) :
      |q.1| ≤ (k : ℤ))]
  simp only [clip, innerGain, he]
  simp [shifted]

omit [MeasurableSpace Ω] in
lemma clip_shift_le (hn : D.Good ω) (r : ℕ) (p : ℝ) (X : Profile ℝ) :
    clip D r (ω,shifted r p X) ≤ clip D r (ω,X) + |p| * r := by
  have he : D.near r ω (shifted r p X) ≤
      D.near r ω X + |p| * r := by
    obtain ⟨q,hq,hv⟩ := (hn.2 r (shifted r p X)).1
    have hh := (hn.2 r X).2 (mem_image_of_mem _ hq)
    have hi := hq.2
    have hi' : |(q.1 : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hi
    have hj := (le_abs_self (p * (q.1 : ℝ))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hi' (abs_nonneg p)))
    rw [← hv, offer, shifted, overlap_symm hi]
    unfold offer at hh
    linarith only [hh, hj]
  have hz : shifted r p X 0 = X 0 := by simp [shifted]
  apply max_le
  · apply le_trans _ (add_le_add (le_max_left (innerGain D r (ω,X)) _) (le_refl _))
    unfold innerGain
    simp only [hz]
    linarith only [he]
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))

lemma shifted_clip_int (hn : D.Good ω) (hc : D.Fit P)
    (hf : MemLp (fun X => clip D r (ω,X)) 2 ν) (hk : r ≤ k) (p : ℝ) :
    Integrable (fun X => clip D r (ω,shifted k p X)) ν := by
  have hm : Measurable (shifted k p) := Measurable.of_eval fun i =>
    (measurable_pi_apply i).add measurable_const
  refine ((hf.integrable one_le_two).norm.add
    (integrable_const (|p| * r + |D.b * (r / D.b^2)|))).mono'
    ((clip_section hc r).comp hm).aestronglyMeasurable ?_
  filter_upwards with X
  simp only [Pi.add_apply, Real.norm_eq_abs, clip_tilt hn hk]
  apply abs_le.mpr
  constructor
  · apply le_trans _ (le_max_right _ _)
    linarith only [le_abs_self (D.b * (r / D.b^2)), abs_nonneg (clip D r (ω,X)),
      show 0 ≤ |p| * (r : ℝ) by positivity]
  · exact (clip_shift_le hn r p X).trans
      (add_le_add (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _)))

/-- On a good clock section, the second derivative is the same at the
two radii because the functions of the slope are identical. -/
lemma clip_row (hd : 0 < d) (hw : Gaussian.Walk ν d) (hc : D.Fit P) (hr : 0 < r)
    (hn : D.Good ω) (hf : MemLp (fun X => clip D r (ω,X)) 2 ν) :
    row ν d (clip D r) (2*r) ω = row ν d (clip D r) r ω := by
  let F := fun X => clip D r (ω,X)
  have hk : r ≤ 2*r := by omega
  have he : fixedMean ν F (2*r) = fixedMean ν F r := by
    funext p
    exact integral_congr_ae (ae_of_all _ fun X => clip_tilt hn hk p X)
  unfold row
  rw [fixed_test hd hw (by omega : 0 < 2*r) (clip_section hc r) hf
      (shifted_clip_int hn hc hf hk),
    fixed_test hd hw hr (clip_section hc r) hf (shifted_clip_int hn hc hf le_rfl)]
  exact congrArg (fun f => (d : ℝ)^2 * deriv (deriv f) 0) he

lemma clip_cancel (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : D.Fit P) (hr : 0 < r)
    (hf : MemLp (clip D r) 2 (P.prod ν)) :
    covariance (clip D r) (squareInc (2*r)) (P.prod ν) =
      covariance (clip D r) (squareInc r) (P.prod ν) := by
  rw [← integral_row hw hf, ← integral_row hw hf]
  refine integral_congr_ae ?_
  filter_upwards [hc.good,
    hf.integrable_sq.prod_right_ae] with ω hn hi
  exact clip_row hd hw hc hr hn
    ((memLp_two_iff_integrable_sq (clip_section hc r).aestronglyMeasurable).mpr hi)

lemma covariance_diff (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : D.Fit P) (hr : 0 < r)
    (hg : MemLp D.gain 2 (P.prod ν))
    (hf : MemLp (D.gain - clip D r) 2 (P.prod ν)) :
    D.gainCov P ν (2*r) - D.gainCov P ν r =
      covariance (D.gain - clip D r) (squareInc (2*r)) (P.prod ν) -
      covariance (D.gain - clip D r) (squareInc r) (P.prod ν) := by
  have hj : MemLp (clip D r) 2 (P.prod ν) := by
    simpa only [sub_sub_cancel] using hg.sub hf
  rw [covariance_sub_left hg hj (square_mem P hw _),
    covariance_sub_left hg hj (square_mem P hw _), clip_cancel hd hw hc hr hj,
    sub_sub_sub_cancel_right]
  rfl

/-- The covariance at radius r, up to the response, with the constants of the moments. -/
theorem covariance_bound (hd : 0 < d) (hw : Gaussian.Walk ν d) (hc : D.Fit P)
    (hb : 1 ≤ D.b) (hl : MemLp D.gain 2 (P.prod ν)) {A H M : ℝ} (hM : 0 < M) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hg : Endgame.Moment (P.prod ν) D.gain (2*(M+2)+2) A D.b)
    (he : ∀ r : ℕ, D.b^2 ≤ r →
      (P.prod ν).real (D.far r) ≤ H * ((r:ℝ) / D.b^2)^(-(2*(M+2)+2))) (hr : D.b^2 ≤ (r:ℝ)) :
    |(d:ℝ)^2 * D.response P ν - D.gainCov P ν r| ≤
      2*(3*(4*(A+H) + fourth d)) * D.b^3 * ((r : ℝ) / D.b^2)^(-M) := by
  have hf := fourth_pos d
  have hp := zero_lt_one.trans_le hb
  refine sum_doublings hp hM (by positivity) (covariance_limit hc hw hd hl) (fun r hr => ?_) r hr
  have hr' : 0 < (r:ℝ) := (sq_pos_of_pos hp).trans_le hr
  have hr₂ : (0 : ℝ) < ((2*r : ℕ) : ℝ) := by push_cast; positivity
  have ha : 0 < D.b * ((r : ℝ) / D.b^2) ^ (-(M+2)) := by positivity
  have h := clip_error hc hb (by linarith : 0 < M+2) hg he hr
  rw [covariance_diff hd hw hc (by exact_mod_cast hr') hl h.1]
  refine (abs_sub _ _).trans ((add_le_add (covariance_size hw ha h hr₂)
    (covariance_size hw ha h hr')).trans_eq ?_)
  push_cast
  ring

/-- The upper bound for the response, from the covariance at one radius. -/
theorem response_upper (hd : 0 < d) (hw : Gaussian.Walk ν d) (hb : 1 ≤ D.b) {G C : ℝ}
    (hG : 0 ≤ G) (hg : Second (P.prod ν) D.gain G D.b) (hC : 0 < C)
    (h : ∀ r : ℕ, D.b^2 ≤ r → |(d:ℝ)^2 * D.response P ν - D.gainCov P ν r| ≤
      C * D.b^3 * ((r : ℝ) / D.b^2)^(-(1:ℝ))) :
    D.response P ν ≤ (2*(G + fourth d) + C) / (d:ℝ)^2 * D.b^3 := by
  have hp := zero_lt_one.trans_le hb
  exact ceiling_upper (K := D.gainCov P ν) (by exact_mod_cast hd)
    (add_pos_of_nonneg_of_pos hG (fourth_pos d)) hC hb
    (fun r hr => covariance_size hw hp hg ((sq_pos_of_pos hp).trans_le hr)) h

end TetrominoDeposition.Mix.Respond
