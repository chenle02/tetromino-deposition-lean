/-
Le Chen. Brownian motion with continuous paths exists, proof of Mix.BrownianExistence.
-/
module

public import TetrominoDeposition.Mix.BrownianTarget
public import TetrominoDeposition.Mix.DyadicPath
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}

/-- The fourth moment bound for a centred normal variable with variance v. -/
lemma gaussian_tail : ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ≥0) (ε : ℝ), 0 < ε →
    gaussianReal 0 v {x | ε ≤ |x|} ≤ ENNReal.ofReal (K * v ^ 2 / ε ^ 4) := by
  refine ⟨∫ x, x ^ 4 ∂gaussianReal 0 1, integral_nonneg fun x => by positivity, ?_⟩
  intro v ε hε
  have law : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  have int : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine this.congr (.of_forall fun x => ?_)
    simp [Even.pow_abs (by decide : Even 4)]
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (f := fun x => (√(v : ℝ) * x) ^ 4) (.of_forall fun x => by positivity)
    ((int.const_mul (√(v : ℝ) ^ 4)).congr (.of_forall fun x => (mul_pow _ _ _).symm)) (ε ^ 4)
  have sq : √(v : ℝ) ^ 4 = (v : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt v.coe_nonneg]
  have val : ∫ x, (√(v : ℝ) * x) ^ 4 ∂gaussianReal 0 1 =
      (∫ x, x ^ 4 ∂gaussianReal 0 1) * (v : ℝ) ^ 2 := by
    simp_rw [mul_pow, sq]
    rw [integral_const_mul, mul_comm]
  rw [val] at mk
  rw [← law, Measure.map_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop)),
    ← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans mk
  intro x hx
  have : ε ≤ |√(v : ℝ) * x| := hx
  change ε ^ 4 ≤ (√(v : ℝ) * x) ^ 4
  rw [← Even.pow_abs (by decide : Even 4) (√(v : ℝ) * x)]
  gcongr

/-- The same bound for the increments of a process with the laws of Brownian motion. -/
lemma increment_tail : ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal Y P → ∀ (s t : ℝ≥0) (n : ℕ), |(s : ℝ) - t| ≤ 1 / 2 ^ n →
    P {ω | (9 / 10) ^ n ≤ |Y s ω - Y t ω|} ≤ ENNReal.ofReal (K * (2500 / 6561) ^ n) := by
  obtain ⟨K, hK, tail⟩ := gaussian_tail
  refine ⟨K, hK, fun {Ω} _ {P Y} hY s t n hst => ?_⟩
  have h := hY.hasLaw_sub s t
  have m : MeasurableSet {x : ℝ | (9 / 10) ^ n ≤ |x|} :=
    measurableSet_le measurable_const (by fun_prop)
  change P ((Y s - Y t) ⁻¹' {x : ℝ | (9 / 10) ^ n ≤ |x|}) ≤ _
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable m, h.map_eq]
  refine (tail _ _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have b : ((nnDist (s : ℝ) (t : ℝ) : ℝ≥0) : ℝ) ≤ 1 / 2 ^ n := by
    rwa [coe_nnDist, Real.dist_eq]
  calc K * ((nnDist (s : ℝ) (t : ℝ) : ℝ≥0) : ℝ) ^ 2 / ((9 / 10) ^ n) ^ 4
      ≤ K * (1 / 2 ^ n) ^ 2 / ((9 / 10) ^ n) ^ 4 := by gcongr
    _ = K * (((1 / 2) ^ 2) ^ n / ((9 / 10) ^ 4) ^ n) := by
        rw [← one_div_pow]
        simp only [← pow_mul]
        rw [mul_comm n 2, mul_comm n 4, mul_div_assoc]
    _ = K * (2500 / 6561) ^ n := by
        rw [← div_pow]
        norm_num

/-- Almost surely the dyadic increments are small. -/
lemma small_steps (hY : IsPreBrownianReal Y P) : ∀ᵐ ω ∂P, SmallSteps fun t => Y t ω := by
  obtain ⟨K, hK, tail⟩ := increment_tail
  refine ae_all_iff.2 fun N => ?_
  let bad (n : ℕ) : Set Ω := ⋃ k ∈ Finset.range (N * 2 ^ n),
    {ω | (9 / 10) ^ n ≤ |Y (dyad n (k + 1)) ω - Y (dyad n k) ω|}
  have bound (n : ℕ) : P (bad n) ≤ ENNReal.ofReal (N * K * (5000 / 6561) ^ n) := by
    calc P (bad n) ≤ ∑ k ∈ Finset.range (N * 2 ^ n), ENNReal.ofReal (K * (2500 / 6561) ^ n) := by
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine tail hY _ _ n (le_of_eq ?_)
          unfold dyad
          push_cast
          rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      _ = ENNReal.ofReal (N * K * (5000 / 6561) ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          rw [show (5000 / 6561 : ℝ) = 2 * (2500 / 6561) by norm_num, mul_pow]
          ring
  have fin : ∑' n, P (bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum bound)
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
      (N * K)).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with ω hω
  filter_upwards [hω] with n hn k hk
  by_contra c
  exact hn (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, (not_le.1 c).le⟩)

/-- At a fixed time the values at the dyadic floors converge to the process almost surely. -/
lemma floor_tendsto (hY : IsPreBrownianReal Y P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y (dyadFloor n t) ω) atTop (𝓝 (Y t ω)) := by
  obtain ⟨K, hK, tail⟩ := increment_tail
  let bad (n : ℕ) : Set Ω := {ω | (9 / 10) ^ n ≤ |Y (dyadFloor n t) ω - Y t ω|}
  have fin : ∑' n, P (bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n => tail hY (dyadFloor n t) t n ?_)
    · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
        K).tsum_ofReal_ne_top
    · have a := NNReal.coe_le_coe.2 (dyadFloor_le n t)
      have b := NNReal.coe_lt_coe.2 (lt_dyadFloor n t)
      push_cast at b
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) < 1 / 2 ^ n by positivity]
  filter_upwards [ae_eventually_notMem fin] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [hω] with n hn
  rw [Real.dist_eq]
  exact (not_le.1 hn).le

/-- The event of small steps is measurable when each value is. -/
lemma measurable_small (mY : ∀ t, Measurable (Y t)) :
    MeasurableSet {ω | SmallSteps fun t => Y t ω} := by
  simp only [SmallSteps, eventually_atTop, ofPred_forall, ofPred_exists]
  refine .iInter fun N => .iUnion fun m => .iInter fun n => .iInter fun _ => .iInter fun k =>
    .iInter fun _ => measurableSet_le ?_ measurable_const
  exact continuous_abs.measurable.comp ((mY _).sub (mY _))

theorem continuousVersion : ContinuousVersion.{u} := by
  classical
  intro Ω _ P X hX
  let Y (t : ℝ≥0) : Ω → ℝ := (hX.aemeasurable t).mk
  have mY (t : ℝ≥0) : Measurable (Y t) := (hX.aemeasurable t).measurable_mk
  have eY (t : ℝ≥0) : X t =ᵐ[P] Y t := (hX.aemeasurable t).ae_eq_mk
  have hY : IsPreBrownianReal Y P := hX.congr eY
  let G : Set Ω := {ω | SmallSteps fun t => Y t ω} ∩ {ω | Y 0 ω = 0}
  have mG : MeasurableSet G := (measurable_small mY).inter (mY 0 (measurableSet_singleton 0))
  have ex (ω : Ω) : ∃ w : ℝ≥0 → ℝ, (Continuous w ∧ w 0 = 0) ∧
      ∀ t, Tendsto (fun n => G.indicator (Y (dyadFloor n t)) ω) atTop (𝓝 (w t)) := by
    by_cases hω : ω ∈ G
    · have small : SmallSteps fun t => Y t ω := hω.1
      obtain ⟨w, cw, lw⟩ := exists_continuous_limit small
      refine ⟨w, ⟨cw, ?_⟩, fun t => ?_⟩
      · refine tendsto_nhds_unique (lw 0) ?_
        have z : Y 0 ω = 0 := hω.2
        simp only [dyadFloor_zero, z]
        exact tendsto_const_nhds
      · simpa only [indicator_of_mem hω] using lw t
    · refine ⟨fun _ => 0, ⟨continuous_const, rfl⟩, fun t => ?_⟩
      simpa only [indicator_of_notMem hω] using tendsto_const_nhds
  choose W cW lW using ex
  refine ⟨W, measurable_pi_iff.2 fun t => ?_, cW, fun t => ?_⟩
  · exact measurable_of_tendsto_metrizable (fun n => (mY (dyadFloor n t)).indicator mG)
      (tendsto_pi_nhds.2 fun ω => lW ω t)
  · filter_upwards [small_steps hY, hY.eval_zero_ae_eq_zero, floor_tendsto hY t, eY t]
      with ω a b c e
    have hω : ω ∈ G := ⟨a, b⟩
    have l := lW ω t
    simp only [indicator_of_mem hω] at l
    exact (tendsto_nhds_unique l c).trans e.symm

/-- One Brownian motion with all paths continuous, on a space in any universe. -/
lemma exists_brownian : ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S),
    IsProbabilityMeasure P ∧ ∃ W : S → ℝ≥0 → ℝ, Measurable W ∧
      (∀ ω, Continuous (W ω) ∧ W ω 0 = 0) ∧ IsPreBrownianReal (fun t ω => W ω t) P := by
  let μ : Measure (ℝ≥0 → ℝ) := projectiveLimit (α := fun _ => ℝ) BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  have hμ := isProjectiveLimit_projectiveLimit
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  have pμ : IsProbabilityMeasure μ := by
    unfold μ
    infer_instance
  have up : Measurable (ULift.up : (ℝ≥0 → ℝ) → ULift.{u} (ℝ≥0 → ℝ)) := measurable_up
  have hX : IsPreBrownianReal (fun t (x : ULift.{u} (ℝ≥0 → ℝ)) => x.down t) (μ.map ULift.up) := by
    refine ⟨fun I => ⟨?_, ?_⟩⟩
    · exact ((Finset.measurable_restrict I).comp measurable_down).aemeasurable
    · change (μ.map ULift.up).map (I.restrict ∘ ULift.down) = _
      rw [Measure.map_map ((Finset.measurable_restrict I).comp measurable_down) up]
      exact hμ I
  obtain ⟨W, mW, cW, eW⟩ := continuousVersion _ _ _ hX
  exact ⟨_, inferInstance, μ.map ULift.up,
    (Measure.isProbabilityMeasure_map_iff up.aemeasurable).mpr pμ,
    W, mW, cW, hX.congr fun t => (eW t).symm⟩

theorem brownianFamily : BrownianFamily.{u} := by
  intro ι
  obtain ⟨S, _, P, _, W, mW, cW, hW⟩ := exists_brownian.{u}
  refine ⟨ι → S, inferInstance, Measure.infinitePi fun _ => P, inferInstance,
    fun ω i => W (ω i), measurable_pi_iff.2 fun i => mW.comp (measurable_pi_apply i),
    fun ω i => cW (ω i), iIndepFun_infinitePi fun _ => mW, fun i => ⟨⟨fun I => ?_⟩, ?_⟩⟩
  · have e := measurePreserving_eval_infinitePi (fun _ : ι => P) i
    exact (hW.hasLaw I).comp ⟨e.measurable.aemeasurable, e.map_eq⟩
  · exact .of_forall fun ω => (cW (ω i)).1

/-- Unit E1. -/
theorem brownianExistence : BrownianExistence.{u} := ⟨continuousVersion, brownianFamily⟩

end TetrominoDeposition.Mix
