/-
Le Chen. The L¹ mean ergodic theorem for a measure-preserving map σ of a probability space:
the Birkhoff averages of an integrable g converge in L¹ to an integrable A with the same mean.
For g in L² the averages are Cauchy in L¹ by the L² theorem (`koopman_tendsto`) and (∫|h|)² ≤
∫h² (variance ≥ 0). A general g is truncated at level K; averaging does not increase the L¹
norm. L¹ is complete. Book, Chapter 14 (I5).
-/
module

public import TetrominoDeposition.Speed.KoopmanIterate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Speed

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {σ : α → α}

lemma integral_abs_le_norm (H : Lp ℝ 2 μ) : ∫ x, |H x| ∂μ ≤ ‖H‖ := by
  have hm := Lp.memLp H
  have hv := variance_nonneg (|(H : α → ℝ)|) μ
  rw [variance_eq_sub hm.abs] at hv
  simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at hv
  have hn : ‖H‖ ^ 2 = ∫ x, H x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have h2 : (∫ x, |H x| ∂μ) ^ 2 ≤ ‖H‖ ^ 2 := by
    rw [hn]
    linarith
  exact (pow_le_pow_iff_left₀ (integral_nonneg fun x => abs_nonneg _) (norm_nonneg _)
    two_ne_zero).1 h2

lemma integral_comp_iterate (hσ : MeasurePreserving σ μ μ) {h : α → ℝ}
    (hh : Integrable h μ) (k : ℕ) : ∫ x, h (σ^[k] x) ∂μ = ∫ x, h x ∂μ := by
  have hk := hσ.iterate k
  have e := integral_map hk.measurable.aemeasurable
    (by rw [hk.map_eq]; exact hh.aestronglyMeasurable) (f := h)
  rw [hk.map_eq] at e
  exact e.symm

lemma integrable_comp_iterate (hσ : MeasurePreserving σ μ μ) {h : α → ℝ}
    (hh : Integrable h μ) (k : ℕ) : Integrable (fun x => h (σ^[k] x)) μ :=
  ((hσ.iterate k).integrable_comp hh.aestronglyMeasurable).2 hh

lemma integral_birkhoffAverage (hσ : MeasurePreserving σ μ μ) {h : α → ℝ}
    (hh : Integrable h μ) (n : ℕ) :
    ∫ x, birkhoffAverage ℝ σ h n x ∂μ = (n:ℝ)⁻¹ * n * ∫ x, h x ∂μ := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_comp_iterate hσ hh k]
  simp only [integral_comp_iterate hσ hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Averaging does not increase the L¹ norm. -/
lemma integral_abs_birkhoffAverage_le (hσ : MeasurePreserving σ μ μ) {h : α → ℝ}
    (hh : Integrable h μ) (n : ℕ) :
    ∫ x, |birkhoffAverage ℝ σ h n x| ∂μ ≤ ∫ x, |h x| ∂μ := by
  have hb := integrable_birkhoffAverage (R := ℝ) (n := n) hσ hh
  calc ∫ x, |birkhoffAverage ℝ σ h n x| ∂μ
      ≤ ∫ x, birkhoffAverage ℝ σ (fun x => |h x|) n x ∂μ := by
        refine integral_mono hb.abs (integrable_birkhoffAverage (R := ℝ) (n := n) hσ hh.abs) fun x => ?_
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = (n:ℝ)⁻¹ * n * ∫ x, |h x| ∂μ := integral_birkhoffAverage hσ hh.abs n
    _ ≤ ∫ x, |h x| ∂μ := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp only [Nat.cast_zero, inv_zero, zero_mul]
          exact integral_nonneg fun x => abs_nonneg _
        · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]

/-- For g in L² the averages are Cauchy in L¹. -/
lemma l2_cauchy (hσ : MeasurePreserving σ μ μ) {g : α → ℝ} (hg : MemLp g 2 μ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ x, |birkhoffAverage ℝ σ g m x - birkhoffAverage ℝ σ g n x| ∂μ < ε := by
  obtain ⟨L, hL⟩ := koopman_tendsto hσ (hg.toLp g)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq ε hε
  refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
  rw [dist_eq_norm]
  refine le_of_eq_of_le ?_ (integral_abs_le_norm _)
  have e (k : ℕ) : ((birkhoffAverage ℝ (koopman hσ) id k (hg.toLp g) : Lp ℝ 2 μ) : α → ℝ)
      =ᵐ[μ] birkhoffAverage ℝ σ g k :=
    (koopman_birkhoffAverage hσ _ k).trans
      (QuasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hσ.quasiMeasurePreserving
        hg.coeFn_toLp k)
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (birkhoffAverage ℝ (koopman hσ) id m (hg.toLp g))
    (birkhoffAverage ℝ (koopman hσ) id n (hg.toLp g)), e m, e n] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

lemma clamp_abs {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : |max (-K) (min K y)| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clamp_eq {K y : ℝ} (h : |y| ≤ K) : max (-K) (min K y) = y := by
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

lemma clamp_sub {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : |y - max (-K) (min K y)| ≤ |y| := by
  rcases le_total y K with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-K) y with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h2, abs_le, abs_of_nonpos (by linarith : y ≤ 0)]
      constructor <;> linarith
  · rw [min_eq_left h1, max_eq_right (by linarith : -K ≤ K), abs_le,
      abs_of_nonneg (by linarith : 0 ≤ y)]
    constructor <;> linarith

lemma dist_toL1_eq {f h : α → ℝ} (hf : Integrable f μ) (hh : Integrable h μ) :
    dist (hf.toL1 f) (hh.toL1 h) = ∫ x, |f x - h x| ∂μ := by
  rw [dist_edist, Integrable.edist_toL1_toL1,
    integral_eq_lintegral_of_nonneg_ae (f := fun x => |f x - h x|)
      (Eventually.of_forall fun x => abs_nonneg _) ((hf.sub hh).abs.aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [edist_dist, Real.dist_eq]

/-- The L¹ mean ergodic theorem. -/
theorem l1_meanErgodic (hσ : MeasurePreserving σ μ μ) {g : α → ℝ} (hg : Integrable g μ) :
    ∃ A : α → ℝ, Integrable A μ ∧ ∫ x, A x ∂μ = ∫ x, g x ∂μ ∧
      Tendsto (fun n => ∫ x, |birkhoffAverage ℝ σ g n x - A x| ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) := integrable_birkhoffAverage (R := ℝ) (n := n) hσ hg
  set a : ℕ → α →₁[μ] ℝ := fun n => (hb n).toL1 _ with ha
  -- truncations
  set gK : ℕ → α → ℝ := fun K x => max (-(K:ℝ)) (min K (g x)) with hgK
  have hgKm (K : ℕ) : MemLp (gK K) 2 μ := by
    refine MemLp.of_bound ?_ K (Eventually.of_forall fun x => ?_)
    · exact ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        hg.aestronglyMeasurable)
    · rw [Real.norm_eq_abs]; exact clamp_abs (Nat.cast_nonneg K) _
  have hgKi (K : ℕ) : Integrable (gK K) μ := (hgKm K).integrable one_le_two
  have hdK : Tendsto (fun K : ℕ => ∫ x, |g x - gK K x| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun K x => |g x - gK K x|) (f := fun _ => (0:ℝ)) (fun x => |g x|)
      (fun K => (hg.sub (hgKi K)).abs.aestronglyMeasurable) hg.abs
      (fun K => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs]; exact clamp_sub (Nat.cast_nonneg K) _)
      (Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq (by
        filter_upwards [eventually_ge_atTop (⌈|g x|⌉₊)] with K hK
        have : |g x| ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 hK)
        simp only [hgK, clamp_eq this, sub_self, abs_zero]))
    simpa only [integral_zero] using h
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := (hdK.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).exists
    obtain ⟨N, hN⟩ := l2_cauchy hσ (hgKm K) (show (0:ℝ) < ε/3 by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [ha, dist_toL1_eq]
    have hd (k : ℕ) := integral_abs_birkhoffAverage_le hσ (hg.sub (hgKi K)) k
    have i1 (k : ℕ) := (integrable_birkhoffAverage (R := ℝ) (n := k) hσ (hg.sub (hgKi K))).abs
    have i2 := ((integrable_birkhoffAverage (R := ℝ) (n := m) hσ (hgKi K)).sub
      (integrable_birkhoffAverage (R := ℝ) (n := n) hσ (hgKi K))).abs
    have hle : ∫ x, |birkhoffAverage ℝ σ g m x - birkhoffAverage ℝ σ g n x| ∂μ ≤
        ∫ x, (|birkhoffAverage ℝ σ (g - gK K) m x| +
          |birkhoffAverage ℝ σ (gK K) m x - birkhoffAverage ℝ σ (gK K) n x| +
          |birkhoffAverage ℝ σ (g - gK K) n x|) ∂μ := by
      refine integral_mono ((hb m).sub (hb n)).abs (((i1 m).add i2).add (i1 n)) fun x => ?_
      simp only [birkhoffAverage_sub_apply]
      have t1 := abs_sub_le (birkhoffAverage ℝ σ g m x) (birkhoffAverage ℝ σ (gK K) m x)
        (birkhoffAverage ℝ σ g n x)
      have t2 := abs_sub_le (birkhoffAverage ℝ σ (gK K) m x) (birkhoffAverage ℝ σ (gK K) n x)
        (birkhoffAverage ℝ σ g n x)
      rw [abs_sub_comm (birkhoffAverage ℝ σ (gK K) n x)] at t2
      linarith
    rw [integral_add (f := fun x => |birkhoffAverage ℝ σ (g - gK K) m x| +
        |birkhoffAverage ℝ σ (gK K) m x - birkhoffAverage ℝ σ (gK K) n x|)
        (g := fun x => |birkhoffAverage ℝ σ (g - gK K) n x|) ((i1 m).add i2) (i1 n),
      integral_add (f := fun x => |birkhoffAverage ℝ σ (g - gK K) m x|)
        (g := fun x => |birkhoffAverage ℝ σ (gK K) m x - birkhoffAverage ℝ σ (gK K) n x|)
        (i1 m) i2] at hle
    have := hN m hm n hn
    have hK' : ∫ x, |(g - gK K) x| ∂μ < ε / 3 := hK
    linarith [hd m, hd n]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hLi : Integrable L μ := L1.integrable_coeFn L
  have hdist (n : ℕ) : dist (a n) L = ∫ x, |birkhoffAverage ℝ σ g n x - L x| ∂μ := by
    conv_lhs => rw [← Integrable.toL1_coeFn L hLi]
    exact dist_toL1_eq (hb n) hLi
  have hT : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ σ g n x - L x| ∂μ) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 hL).congr hdist
  refine ⟨L, hLi, ?_, hT⟩
  -- the means: ∫ avg_n g = ∫ g for n ≥ 1, and |∫ avg_n g - ∫ L| ≤ ∫ |avg_n g - L|
  have hm : Tendsto (fun n => ∫ x, birkhoffAverage ℝ σ g n x ∂μ) atTop (𝓝 (∫ x, L x ∂μ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) hT)
    rw [← integral_sub (hb n) hLi, Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  have hc' : Tendsto (fun n => ∫ x, birkhoffAverage ℝ σ g n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_nhds_of_eventually_eq (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [integral_birkhoffAverage hσ hg n,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul])
  exact tendsto_nhds_unique hm hc'

end TetrominoDeposition.Speed
