/-
Le Chen. L:mix-curvature: at one age the mean gain has two continuous
derivatives in the slope, and the second is a limit of covariances. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Respond.Age

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Respond

open Graphical (Profile)
open Endgame (deltaWalk)
open Endgame.Curvature

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Age Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {N : Ω → ℕ}

/-- Two derivatives under the integral, both continuous near zero. -/
lemma smooth {μ : Measure Ω} {g a b : Ω → ℝ} (h : Dominated μ g a b) :
    ContDiffAt ℝ 2 (transform μ g a b) 0 := by
  let U := Ioo (-1:ℝ) 1
  have small {p : ℝ} (hp : p ∈ U) : |p| < 1 := abs_lt.mpr hp
  let T₁ := fun p => ∫ w, kernel₁ (g w) (a w) (b w) p ∂μ
  let T₂ := fun p => ∫ w, kernel₂ (g w) (a w) (b w) p ∂μ
  have d₁ (p : ℝ) (hp : p ∈ U) : HasDerivAt (transform μ g a b) (T₁ p) p := (h.first (small hp)).2
  have d₂ (p : ℝ) (hp : p ∈ U) : HasDerivAt T₁ (T₂ p) p :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x w => kernel₁ (g w) (a w) (b w) x)
      (F' := fun x w => kernel₂ (g w) (a w) (b w) x)
      (Ioo_mem_nhds hp.1 hp.2)
      (Eventually.of_forall fun x => (h.meas₁ x).aestronglyMeasurable)
      (h.first (small hp)).1 (h.meas₂ p).aestronglyMeasurable
      (ae_of_all _ fun w x hx => (kernel_bounds _ _ _ x (small hx).le).2.2)
      h.int (ae_of_all _ fun w x _ => kernel₁_deriv _ _ _ x)).2
  have c : ContinuousOn T₂ U := continuousOn_of_dominated
    (fun x _ => (h.meas₂ x).aestronglyMeasurable)
    (fun x hx => ae_of_all _ fun w => (kernel_bounds _ _ _ x (small hx).le).2.2) h.int
    (ae_of_all _ fun w => by unfold kernel₂ kernel; fun_prop)
  have s₁ : ContDiffOn ℝ (0+1) T₁ U := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun p hp => (d₂ p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (c.congr fun p hp => (d₂ p hp).deriv)
  have s₂ : ContDiffOn ℝ (1+1) (transform μ g a b) U := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun p hp => (d₁ p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [zero_add] at s₁
    exact s₁.congr fun p hp => (d₁ p hp).deriv
  rw [one_add_one_eq_two] at s₂
  exact s₂.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))

omit [MeasurableSpace Ω] in
lemma compare_heights {ω : Ω} {U V : Profile ℝ} {z : ℝ}
    (h : D.Good ω) (hu : ∀ p ∈ D.offers ω, U p.1 ≤ V p.1 + z) :
    D.top ω U ≤ D.top ω V + z := by
  obtain ⟨p, hp, he⟩ := (h.1 U).1
  have hm := (h.1 V).2 (mem_image_of_mem _ hp)
  unfold offer at hm he
  linarith only [he, hm, hu p hp]

lemma height_agree {ω : Ω} {U V : Profile ℝ} (h : D.Good ω)
    (hu : ∀ p ∈ D.offers ω, U p.1 = V p.1) : D.top ω U = D.top ω V := by
  apply le_antisymm
  · have := compare_heights (z := 0) h fun p hp => (add_zero (V p.1)).symm ▸ (hu p hp).le
    rwa [add_zero] at this
  · have := compare_heights (z := 0) h fun p hp => (add_zero (U p.1)).symm ▸ (hu p hp).ge
    rwa [add_zero] at this

lemma Covers.enlarge (h : Covers P D N) (r : ℕ) :
    Covers P D (fun w => max (N w) r) := by
  refine ⟨h.meas.max measurable_const, ?_, ?_⟩
  · intro z
    have hm := h.meas
    refine ((h.exp z).add (integrable_const (Real.exp (z * r)))).mono'
      (by fun_prop) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total (N w) r with hw | hw
    · rw [max_eq_right hw]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [max_eq_left hw]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  · filter_upwards [h.covers] with w hw
    refine ⟨hw.1, hw.2.1.trans_le (le_max_left ..), fun p hp => (hw.2.2 p hp).trans ?_⟩
    exact_mod_cast le_max_left (N w) r

omit [IsProbabilityMeasure P] in
lemma Covers.real_meas (h : Covers P D N) : Measurable fun w : Ω × Profile ℝ => (N w.1 : ℝ) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (h.meas.comp measurable_fst)

omit [IsProbabilityMeasure P] in
/-- Integrate in the profile first. The variance of the increment across
the interval is 2Nd even though the radius is random on the clock space. -/
lemma Covers.linear_exp (h : Covers P D N) (hw : Gaussian.Walk ν d) (a z : ℝ) :
    Integrable (fun w => Real.exp (a * N w.1 + z * across N w)) (P.prod ν) := by
  have hm : Measurable (fun w => Real.exp (a * N w.1 + z * across N w)) :=
    ((measurable_const.mul h.real_meas).add
      (measurable_const.mul (across_meas h.meas))).exp
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with ω
    simp only [Real.exp_add, across]
    exact ((delta_law hw (N ω)).integrable_comp
      (integrable_exp_mul_gaussianReal z)).const_mul _
  · refine (h.exp (a + d * z^2)).congr ?_
    filter_upwards with ω
    simp only [across, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [add_mul, Real.exp_add]
    simp_rw [Real.exp_add]
    rw [integral_const_mul, delta_mgf hw]

lemma Covers.exp_abs (h : Covers P D N) (hw : Gaussian.Walk ν d) (a z : ℝ) :
    Integrable (fun w => Real.exp (a * N w.1 + z * |across N w|)) (P.prod ν) := by
  have hm : Measurable (fun w => Real.exp (a * N w.1 + z * |across N w|)) :=
    ((measurable_const.mul h.real_meas).add
      (measurable_const.mul (across_meas h.meas).norm)).exp
  refine ((h.linear_exp hw a z).add (h.linear_exp hw a (-z))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 (across N w) with hw | hw
  · rw [abs_of_nonneg hw]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hw, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma Covers.tilt_le (h : Covers P D N) (hw : Gaussian.Walk ν d) (p : ℝ) :
    ∀ᵐ w ∂P.prod ν, |D.tilt p w| ≤ |D.gain w| + |p| * N w.1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.covers,
    Measure.quasiMeasurePreserving_snd.ae hw.1] with w hn hx
  let U : Profile ℝ := fun i => w.2 i + p * i
  let z := |p| * (N w.1 : ℝ)
  have hb (q : ℤ × ℝ) (hq : q ∈ D.offers w.1) :
      |p * (q.1 : ℝ)| ≤ z := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn.2.2 q hq) (abs_nonneg _)
  have h₁ := compare_heights (U := U) (V := w.2) (z := z)
    hn.1 (fun q hq => add_le_add le_rfl (abs_le.mp (hb q hq)).2)
  have h₂ := compare_heights (U := w.2) (V := U) (z := z)
    hn.1 (fun q hq => by dsimp [U]; linarith only [(abs_le.mp (hb q hq)).1])
  have hh : |D.tilt p w - D.gain w| ≤ z := by
    unfold Age.tilt Age.gain
    rw [hx, sub_zero]
    dsimp [U] at h₁ h₂
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  linarith only [hh, abs_sub_abs_le_abs_sub (D.tilt p w) (D.gain w)]

lemma Covers.envelope (h : Covers P D N) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hc : D.Fit P) (hl : MemLp D.gain 2 (P.prod ν)) :
    Dominated (P.prod ν) D.gain (linear N d) (quadratic N d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : Measurable (linear N d) := (across_meas h.meas).div_const _
  have hn : Measurable (quadratic N d) :=
    (measurable_const.mul h.real_meas).div_const _
  refine ⟨hc.gain_meas, hm, hn, ?_⟩
  let E := fun w => Real.exp (3 * (|linear N d w| + |quadratic N d w|))
  have he : MemLp E 2 (P.prod ν) := by
    have m : Measurable E := (measurable_const.mul (hm.norm.add hn.norm)).exp
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    refine (h.exp_abs hw (12 / d) (6 / d)).congr ?_
    filter_upwards with w
    dsimp [E, linear, quadratic]
    rw [sq, ← Real.exp_add, abs_div, abs_of_pos hd', abs_of_nonneg
      (by positivity : 0 ≤ 2 * (N w.1 : ℝ) / d)]
    congr 1
    ring
  exact hl.norm.integrable_mul (he.const_mul 2)

def weighted (D : Age Ω) (N : Ω → ℕ) (v : ℝ)
    (p : ℝ) (w : Ω × Profile ℝ) :=
  kernel (D.gain w) (linear N v w) (quadratic N v w) p

lemma Covers.tilt_int (h : Covers P D N) (hc : D.Fit P)
    (hw : Gaussian.Walk ν d) (hl : MemLp D.gain 2 (P.prod ν)) (p : ℝ) :
    Integrable (D.tilt p) (P.prod ν) := by
  have hi : Integrable (fun w => (N w : ℝ)) P := by
    apply (h.exp 1).mono'
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp h.meas).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    change (N w : ℝ) ≤ Real.exp (N w)
    linarith only [Real.add_one_le_exp (N w)]
  have hm : Measurable (D.tilt p) :=
    (hc.moved_meas (f := fun X i => X i + p * (i:ℝ))
      (Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const)).sub
        measurable_const
  refine ((hl.integrable one_le_two).abs.add
    ((hi.comp_fst ν).const_mul |p|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [h.tilt_le hw p] with w h'
  exact (Real.norm_eq_abs _).le.trans h'

lemma Covers.translated (h : Covers P D N) (hc : D.Fit P)
    (hw : Gaussian.Walk ν d) (hd : 0 < d) (hl : MemLp D.gain 2 (P.prod ν))
    {p : ℝ} (hp : |p| ≤ 1) :
    D.slopeMean P ν p =
      transform (P.prod ν) D.gain (linear N d) (quadratic N d) p := by
  have ht := h.tilt_int hc hw hl p
  have hk : Integrable (weighted D N d p) (P.prod ν) :=
    (h.envelope hw hd hc hl).integrable hp
  unfold Age.slopeMean
  change _ = ∫ w, weighted D N d p w ∂P.prod ν
  rw [integral_prod _ ht, integral_prod _ hk]
  refine integral_congr_ae ?_
  filter_upwards [h.covers, ht.prod_right_ae, hk.prod_right_ae] with ω hω hi he
  let F := fun X => D.gain (ω, X)
  have mf : Measurable F := hc.gain_meas.comp (measurable_const.prodMk measurable_id)
  have hs : (fun X => D.tilt p (ω,X)) =ᵐ[ν] fun X => F (shifted (N ω) p X) := by
    filter_upwards [hw.1] with X hX
    have hheight : D.top ω (fun i => X i + p*i) =
        D.top ω (shifted (N ω) p X) := by
      apply height_agree hω.1
      intro q hq
      rw [shifted, overlap_symm (hω.2.2 q hq)]
    simp only [F, Age.tilt, Age.gain, hheight]
    rw [show shifted (N ω) p X 0 = 0 by simp [shifted, hX], sub_zero]
  exact (integral_congr_ae hs).trans (walk_shift hd hw hω.2.1 mf p (hi.congr hs) he)

lemma Covers.mean_deriv (h : Covers P D N) (hc : D.Fit P)
    (hw : Gaussian.Walk ν d) (hd : 0 < d) (hl : MemLp D.gain 2 (P.prod ν)) :
    (∀ᶠ p : ℝ in 𝓝 0, Integrable (D.tilt p) (P.prod ν) ∧
      DifferentiableAt ℝ (D.slopeMean P ν) p) ∧
    HasDerivAt (deriv (D.slopeMean P ν)) (D.response P ν) 0 ∧
    Integrable (fun w => D.gain w * centered N d w) (P.prod ν) ∧
    (d : ℝ)^2 * D.response P ν =
      ∫ w, D.gain w * centered N d w ∂P.prod ν := by
  have he := h.envelope hw hd hc hl
  have hsmall : ∀ᶠ p : ℝ in 𝓝 0, |p| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  have hs : D.slopeMean P ν =ᶠ[𝓝 0]
      transform (P.prod ν) D.gain (linear N d) (quadratic N d) :=
    hsmall.mono fun p hp => h.translated hc hw hd hl hp.le
  constructor
  · filter_upwards [hsmall, hs.eventuallyEq_nhds] with p hp hp'
    exact ⟨h.tilt_int hc hw hl p, ((he.first hp).2.congr_of_eventuallyEq hp').differentiableAt⟩
  have h₂ := he.second.2.congr_of_eventuallyEq hs.deriv
  have hr := h₂.deriv
  refine ⟨by unfold Age.response; rw [hr]; exact h₂, ?_, ?_⟩
  · refine (he.second.1.const_mul ((d : ℝ)^2)).congr ?_
    exact ae_of_all _ fun w => scaled_kernel (by exact_mod_cast hd : 0 < (d : ℝ)) _ w
  · unfold Age.response
    rw [hr, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w =>
      scaled_kernel (by exact_mod_cast hd : 0 < (d : ℝ)) _ w)

lemma Covers.mean_smooth (h : Covers P D N) (hc : D.Fit P)
    (hw : Gaussian.Walk ν d) (hd : 0 < d) (hl : MemLp D.gain 2 (P.prod ν)) :
    ContDiffAt ℝ 2 (D.slopeMean P ν) 0 := by
  have hsmall : ∀ᶠ p : ℝ in 𝓝 0, |p| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  exact (smooth (h.envelope hw hd hc hl)).congr_of_eventuallyEq
    (hsmall.mono fun p hp => h.translated hc hw hd hl hp.le)

omit [IsProbabilityMeasure P] in
lemma budget_int {D : Age Ω} {N : Ω → ℕ}
    {f : Ω × Profile ℝ → ℝ} (h : Covers P D N) (d : ℝ≥0) (hf : MemLp f 2 (P.prod ν)) :
    Integrable (budget ν d f N) P := by
  have hn : Integrable (fun w => (N w : ℝ)^2) P := by
    have hm : Measurable (fun w => (N w : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp h.meas
    refine (h.exp 2).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith only [Real.add_one_le_exp (N w)]) 2
  exact hf.integrable_sq.integral_prod_left.add (hn.const_mul _)

/-- The covariance at radius r tends to the response. No constant of this step is used later. -/
def CovLimit (P : Measure Ω) (D : Age Ω) (ν : Gaussian.Law) (d : ℝ≥0) : Prop :=
  Tendsto (D.gainCov P ν) atTop (𝓝 ((d : ℝ)^2 * D.response P ν))

/-- At fixed clocks the two inner integrals eventually agree. Before
they agree both radii are at most N. This is the only place where the
random radius must be compared with deterministic radii. -/
lemma disappearing (h : Covers P D N) (hw : Gaussian.Walk ν d)
    {f : Ω × Profile ℝ → ℝ} (hf : MemLp f 2 (P.prod ν)) :
    Tendsto (fun r : ℕ => ∫ w, row ν d f (max (N w) r) w - row ν d f r w ∂P)
      atTop (𝓝 0) := by
  have hm (k : ℕ) : AEStronglyMeasurable (row ν d f k) P :=
    (test_product hw hf k).integral_prod_left.aestronglyMeasurable
  have hm' (k : ℕ) : AEStronglyMeasurable (fun w => row ν d f (max (N w) k) w) P := by
    have hh : Measurable (fun p : ℕ × Ω => (hm p.1).mk _ p.2) :=
      measurable_from_prod_countable_right fun j => (hm j).measurable_mk
    refine (hh.comp ((h.meas.max (measurable_const (a := k))).prodMk
      measurable_id)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_all_iff.mpr fun j => (hm j).ae_eq_mk] with w he
    exact (he (max (N w) k)).symm
  have hi := budget_int h d hf
  have he := tendsto_integral_of_dominated_convergence
    (F := fun (r : ℕ) w => row ν d f (max (N w) r) w - row ν d f r w)
    (f := fun _ => 0) (μ := P) (fun w => budget ν d f N w + budget ν d f N w)
    (fun r => (hm' r).sub (hm r)) (hi.add hi) (by
      intro r
      filter_upwards [hf.integrable_sq.prod_right_ae] with w hsq
      rcases le_total r (N w) with hr | hr
      · rw [max_eq_left hr]
        exact (norm_sub_le _ _).trans (add_le_add (row_le hw w hsq le_rfl) (row_le hw w hsq hr))
      · rw [max_eq_right hr]
        rw [sub_self, norm_zero]
        have hn : 0 ≤ budget ν d f N w := (norm_nonneg _).trans (row_le hw w hsq le_rfl)
        exact add_nonneg hn hn) (by
      filter_upwards with w
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (N w)] with r hr
      simp [max_eq_right hr])
  simpa only [integral_zero] using he

lemma covariance_limit (hc : D.Fit P) (hw : Gaussian.Walk ν d)
    (hd : 0 < d) (hl : MemLp D.gain 2 (P.prod ν)) : CovLimit P D ν d := by
  obtain ⟨N, h⟩ := hc.reach
  have hf := hl
  have he := disappearing h hw hf
  have e (r : ℕ) : (∫ w, row ν d D.gain (max (N w) r) w -
      row ν d D.gain r w ∂P) = (d : ℝ)^2 * D.response P ν - D.gainCov P ν r := by
    obtain ⟨_, _, hi, hr⟩ := (h.enlarge r).mean_deriv hc hw hd hl
    have h₁ : Integrable (fun w => row ν d D.gain (max (N w) r) w) P :=
      hi.integral_prod_left
    have h₂ : Integrable (row ν d D.gain r) P :=
      (test_product hw hf r).integral_prod_left
    rw [integral_sub h₁ h₂, integral_row hw hf, hr, integral_prod _ hi]
    rfl
  simp_rw [e] at he
  have hs := (tendsto_const_nhds (x := (d : ℝ)^2 * D.response P ν)).sub he
  unfold CovLimit
  simpa using hs

end TetrominoDeposition.Mix.Respond
