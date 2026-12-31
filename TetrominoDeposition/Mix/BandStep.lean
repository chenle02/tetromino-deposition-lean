/-
Le Chen. Proof of L:exit-band, ninth part: uniform exponential moments
over a short step, and the limits of the error terms.
-/
module

public import TetrominoDeposition.Mix.BandBad

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile good delta)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v r : ℝ}

lemma momentBound_mono {z : ℝ} (hz : 0 < z) {s T : ℝ} (hsT : s ≤ T) :
    momentBound z s ≤ momentBound z T := by
  have h1 : 1 ≤ Real.exp (2 * z) := Real.one_le_exp (by linarith)
  have h2 : 0 ≤ 3 * Real.exp (2 * z) - 1 + z ^ 2 * Real.exp z / 2 := by
    have : 0 ≤ z ^ 2 * Real.exp z / 2 := by positivity
    linarith
  unfold momentBound
  gcongr

lemma flat_exp (h : CentredNoise v P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) {z : ℝ} (hz : 0 < z)
    (x : ℤ) (s : Time) :
    Integrable (fun ω => Real.exp (z * |flat r N W x s ω|)) P ∧
      (∫ ω, Real.exp (z * |flat r N W x s ω|) ∂P) ≤ momentBound z s := by
  have hm : AEStronglyMeasurable (fun ω => Real.exp (z * |flat r N W x s ω|)) P :=
    (Real.measurable_exp.comp ((continuous_abs.measurable.comp
      (flat_meas h.toStickyNoise r x s)).const_mul z)).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[P] fun ω => Real.exp (z * |flat r N W x s ω|) :=
    ae_of_all _ fun ω => (Real.exp_pos _).le
  have hb := flat_moment h hr hr' hz x s
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm h0).1 (hb.trans_lt ENNReal.ofReal_lt_top).ne,
    ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal (by unfold momentBound; positivity) hb

lemma flat_square (h : CentredNoise v P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℤ) (s : Time) :
    MemLp (flat r N W x s) 2 P := by
  have hm := (flat_meas h.toStickyNoise r x s).aestronglyMeasurable (μ := P)
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  refine ((flat_exp h hr hr' one_pos x s).1.const_mul 2).mono' (hm.pow 2) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, one_mul]
  exact exp_square (abs_nonneg _)

omit [IsProbabilityMeasure P] in
lemma noise_exp (h : CentredNoise v P N W) {z : ℝ} (hz : 0 < z) (x : ℤ) {s t : Time}
    (hst : s ≤ t) :
    Integrable (fun ω => Real.exp (z * |noiseStep W x s t ω|)) P ∧
      (∫ ω, Real.exp (z * |noiseStep W x s t ω|) ∂P) ≤
        2 * Real.exp ((t : ℝ) * (z ^ 2 * Real.exp z / 2)) := by
  obtain ⟨i1, b1⟩ := h.moments x s t hst z
  obtain ⟨i2, b2⟩ := h.moments x s t hst (-z)
  rw [abs_of_pos hz] at b1
  rw [abs_neg, abs_of_pos hz, neg_sq] at b2
  have le : ∀ ω, Real.exp (z * |noiseStep W x s t ω|) ≤
      Real.exp (z * (W ω x t - W ω x s)) + Real.exp (-z * (W ω x t - W ω x s)) := by
    intro ω
    unfold noiseStep
    rcases abs_cases (W ω x t - W ω x s) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · linarith [Real.exp_pos (-z * (W ω x t - W ω x s))]
    · rw [show z * -(W ω x t - W ω x s) = -z * (W ω x t - W ω x s) by ring]
      linarith [Real.exp_pos (z * (W ω x t - W ω x s))]
  have hm : Measurable fun ω => Real.exp (z * |noiseStep W x s t ω|) :=
    Real.measurable_exp.comp ((continuous_abs.measurable.comp
      (noiseStep_meas h.toStickyNoise x s t)).const_mul z)
  have i3 : Integrable (fun ω => Real.exp (z * |noiseStep W x s t ω|)) P := by
    refine (i1.add i2).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact le ω
  refine ⟨i3, (integral_mono i3 (i1.add i2) le).trans ?_⟩
  rw [integral_add' i1 i2]
  have ht : ((t : ℝ) - s) * (z ^ 2 * Real.exp z / 2) ≤ (t : ℝ) * (z ^ 2 * Real.exp z / 2) := by
    gcongr
    linarith [s.coe_nonneg]
  linarith [Real.exp_le_exp.2 ht]

lemma exp_split (x y : ℝ) : Real.exp (x + y) ≤ Real.exp (2 * x) + Real.exp (2 * y) := by
  rcases le_total x y with h | h
  · linarith [Real.exp_le_exp.2 (show x + y ≤ 2 * y by linarith), Real.exp_pos (2 * x)]
  · linarith [Real.exp_le_exp.2 (show x + y ≤ 2 * x by linarith), Real.exp_pos (2 * y)]

/-- One variable above all heights of the step and the centre. -/
def cover (r : ℝ) (N : Ω → Counts) (W : Ω → Noise) (C : ℝ) (x : ℤ) (s t : Time) (ω : Ω) : ℝ :=
  ((|flat r N W x s ω| + |flat r N W (x-1) s ω|) +
    (|flat r N W (x+1) s ω| + |noiseStep W x s t ω|)) + |flat r N W x t ω| + (1 + C)

/-- The bound for the exponential moment of `cover`. -/
def coverBound (C T : ℝ) : ℝ :=
  Real.exp (3 * (1 + C)) *
    (4 * momentBound 24 T + 2 * Real.exp (T * (24 ^ 2 * Real.exp 24 / 2)))

lemma cover_exp (h : CentredNoise v P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) (C : ℝ) (x : ℤ)
    {s t T : Time} (hst : s ≤ t) (htT : t ≤ T) :
    Integrable (fun ω => Real.exp (3 * cover r N W C x s t ω)) P ∧
      (∫ ω, Real.exp (3 * cover r N W C x s t ω) ∂P) ≤ coverBound C T := by
  have z0 : (0 : ℝ) < 24 := by norm_num
  have up (y : ℤ) {u : Time} (hu : u ≤ T) := flat_exp h hr hr' z0 y u
  have mb {u : Time} (hu : u ≤ T) : momentBound 24 u ≤ momentBound 24 T :=
    momentBound_mono z0 (NNReal.coe_le_coe.2 hu)
  obtain ⟨i1, b1⟩ := up x (hst.trans htT)
  obtain ⟨i2, b2⟩ := up (x-1) (hst.trans htT)
  obtain ⟨i3, b3⟩ := up (x+1) (hst.trans htT)
  obtain ⟨i5, b5⟩ := up x htT
  obtain ⟨i4, b4⟩ := noise_exp h z0 x hst
  have b4' : Real.exp ((t : ℝ) * (24 ^ 2 * Real.exp 24 / 2)) ≤
      Real.exp ((T : ℝ) * (24 ^ 2 * Real.exp 24 / 2)) := by
    have : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 htT
    gcongr
  have ms := mb (hst.trans htT)
  have mt := mb htT
  have iS := (((i1.add i2).add (i3.add i4)).add i5).const_mul (Real.exp (3 * (1 + C)))
  have le : ∀ ω, Real.exp (3 * cover r N W C x s t ω) ≤ Real.exp (3 * (1 + C)) *
      (Real.exp (24 * |flat r N W x s ω|) + Real.exp (24 * |flat r N W (x-1) s ω|) +
        (Real.exp (24 * |flat r N W (x+1) s ω|) + Real.exp (24 * |noiseStep W x s t ω|)) +
        Real.exp (24 * |flat r N W x t ω|)) := by
    intro ω
    unfold cover
    rw [mul_add 3 _ (1 + C), Real.exp_add, mul_comm (Real.exp _) (Real.exp (3 * (1 + C)))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    set a1 := |flat r N W x s ω|
    set a2 := |flat r N W (x-1) s ω|
    set a3 := |flat r N W (x+1) s ω|
    set a4 := |noiseStep W x s t ω|
    set a5 := |flat r N W x t ω| with h5
    have p5 : 0 ≤ a5 := abs_nonneg _
    have e1 := exp_split (3 * ((a1 + a2) + (a3 + a4))) (3 * a5)
    have e2 := exp_split (6 * (a1 + a2)) (6 * (a3 + a4))
    have e3 := exp_split (12 * a1) (12 * a2)
    have e4 := exp_split (12 * a3) (12 * a4)
    have e5 : Real.exp (2 * (3 * a5)) ≤ Real.exp (24 * a5) := Real.exp_le_exp.2 (by linarith)
    ring_nf at e1 e2 e3 e4 e5 ⊢
    linarith
  have hm : AEStronglyMeasurable (fun ω => Real.exp (3 * cover r N W C x s t ω)) P := by
    have f (y : ℤ) (u : Time) := continuous_abs.measurable.comp (flat_meas h.toStickyNoise r y u)
    have g := continuous_abs.measurable.comp (noiseStep_meas h.toStickyNoise x s t)
    exact (Real.measurable_exp.comp (((((((f x s).add (f (x-1) s)).add
      ((f (x+1) s).add g)).add (f x t))).add_const (1 + C)).const_mul 3)).aestronglyMeasurable
  have i : Integrable (fun ω => Real.exp (3 * cover r N W C x s t ω)) P := by
    refine iS.mono' hm (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact le ω
  refine ⟨i, (integral_mono i iS le).trans ?_⟩
  refine (integral_const_mul _ _).trans_le ?_
  unfold coverBound
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [integral_add' ((i1.add i2).add (i3.add i4)) i5, integral_add' (i1.add i2) (i3.add i4),
    integral_add' i1 i2, integral_add' i3 i4]
  linarith

/-- Powers against exponentials, with any rate. -/
lemma power_exp {k : ℝ} (hk : 0 < k) :
    Tendsto (fun l : ℝ => l ^ 2 * Real.exp (-(k * l))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop hk)
  have h2 := h1.const_mul (k ^ 2)⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun l => ?_
  simp only [Function.comp, id]
  field_simp

/-- With d = exp(-l) the error of the bad event is small against d. -/
theorem small_error {e : ℝ} (he : 0 < e) (A : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ l : ℝ in atTop, l ^ 2 * (3 * Real.exp (-l) +
      3 * (2 * Real.exp (Real.exp (-l) * ((l / 2) ^ 2 * Real.exp (l / 2) / 2) - l / 2 * e))) +
        2 * Real.exp (-l) * A ≤ g := by
  have t1 := (power_exp one_pos).const_mul 3
  have t2 := (power_exp (half_pos he)).const_mul (6 * Real.exp 1)
  have t3 := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (2 * A)
  have t := (t1.add t2).add t3
  simp only [mul_zero, add_zero] at t
  filter_upwards [t.eventually_le_const hg, eventually_ge_atTop 0] with l hl h0
  refine le_trans ?_ hl
  have small : Real.exp (-l) * ((l / 2) ^ 2 * Real.exp (l / 2) / 2) ≤ 1 := by
    have q := exp_square (half_pos (by norm_num : (0:ℝ) < 1)).le |>.trans le_rfl
    have q := exp_square (show 0 ≤ l / 2 by linarith)
    have e1 : Real.exp (-l) * (Real.exp (l / 2) * Real.exp (l / 2)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; simp
    calc _ ≤ Real.exp (-l) * ((2 * Real.exp (l / 2)) * Real.exp (l / 2) / 2) := by gcongr
      _ = Real.exp (-l) * (Real.exp (l / 2) * Real.exp (l / 2)) := by ring
      _ = 1 := e1
  have m : Real.exp (Real.exp (-l) * ((l / 2) ^ 2 * Real.exp (l / 2) / 2) - l / 2 * e) ≤
      Real.exp 1 * Real.exp (-(e / 2 * l)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have := mul_le_mul_of_nonneg_left m (sq_nonneg l)
  rw [one_mul]
  nlinarith

end TetrominoDeposition.Mix
