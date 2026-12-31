/-
Le Chen. Convergence of means from convergence in law and a bound on the second moments, for
C:goe-variance. The limit has a finite second moment and the means converge: truncate at K,
where the error is at most the second moment over K.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Goe.VarianceMoments

variable {ι S R : Type*} [MeasurableSpace S] [MeasurableSpace R] {l : Filter ι}
  {P : Measure S} [IsProbabilityMeasure P] {Q : Measure R} [IsProbabilityMeasure Q]
  {W : ι → S → ℝ} {V : R → ℝ}

/-- Bounded continuous functions are tests for convergence in law. -/
lemma test (h : TendstoInDistribution W l V (fun _ => P) Q) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {K : ℝ} (hK : ∀ x, |φ x| ≤ K) :
    Tendsto (fun i => ∫ ω, φ (W i ω) ∂P) l (𝓝 (∫ y, φ (V y) ∂Q)) :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ K hK)

/-- The truncation of x at K. -/
def clip (K x : ℝ) : ℝ := max (-K) (min K x)

lemma clip_continuous (K : ℝ) : Continuous (clip K) := by
  unfold clip
  fun_prop

lemma clip_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_error {K : ℝ} (hK : 0 < K) (x : ℝ) : |x - clip K x| ≤ x ^ 2 / K := by
  have h0 : 0 ≤ x ^ 2 / K := by positivity
  rw [clip]
  rcases le_total K x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hK]
    nlinarith
  rw [min_eq_right h]
  rcases le_total (-K) x with h' | h'
  · rwa [max_eq_right h', sub_self, abs_zero]
  · rw [max_eq_left h', abs_of_nonpos (by linarith), le_div_iff₀ hK]
    nlinarith

/-- The error of the truncation in the mean. -/
lemma mean_error {X : S → ℝ} (hX : MemLp X 2 P) {K : ℝ} (hK : 0 < K) :
    |∫ ω, X ω ∂P - ∫ ω, clip K (X ω) ∂P| ≤ (∫ ω, X ω ^ 2 ∂P) / K := by
  have mc : AEStronglyMeasurable (fun ω => clip K (X ω)) P :=
    (clip_continuous K).comp_aestronglyMeasurable hX.aestronglyMeasurable
  have ic : Integrable (fun ω => clip K (X ω)) P :=
    Integrable.of_bound mc K (.of_forall fun ω => clip_le hK.le _)
  have i1 : Integrable X P := hX.integrable one_le_two
  rw [← integral_sub i1 ic, ← integral_div]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (i1.sub ic).abs (hX.integrable_sq.div_const K) fun ω => clip_error hK _)

/-- The limit in law of variables with bounded second moments has a finite second moment. -/
lemma limit_memLp [l.NeBot] (h : TendstoInDistribution W l V (fun _ => P) Q) {M : ℝ}
    (hW : ∀ᶠ i in l, MemLp (W i) 2 P ∧ ∫ ω, W i ω ^ 2 ∂P ≤ M) : MemLp V 2 Q := by
  have mV := h.aemeasurable_limit
  have cut (n : ℕ) : ∫ y, min (V y ^ 2) (n : ℝ) ∂Q ≤ M := by
    have hb (x : ℝ) : |min (x ^ 2) (n : ℝ)| ≤ n := by
      rw [abs_of_nonneg (le_min (sq_nonneg x) n.cast_nonneg)]
      exact min_le_right _ _
    refine le_of_tendsto (test h (φ := fun x => min (x ^ 2) (n : ℝ)) (by fun_prop) hb) ?_
    filter_upwards [hW] with i hi
    refine le_trans (integral_mono_of_nonneg (.of_forall fun ω => ?_) hi.1.integrable_sq
      (.of_forall fun ω => min_le_left _ _)) hi.2
    exact le_min (sq_nonneg _) n.cast_nonneg
  have part (n : ℕ) : ∫⁻ y, ENNReal.ofReal (min (V y ^ 2) (n : ℝ)) ∂Q ≤ ENNReal.ofReal M := by
    have mn : AEStronglyMeasurable (fun y => min (V y ^ 2) (n : ℝ)) Q :=
      ((mV.pow_const 2).min aemeasurable_const).aestronglyMeasurable
    have p0 (y : R) : 0 ≤ min (V y ^ 2) (n : ℝ) := le_min (sq_nonneg _) n.cast_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound mn n (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (p0 y)]
      exact min_le_right _ _)) (.of_forall p0)]
    exact ENNReal.ofReal_le_ofReal (cut n)
  have full : ∫⁻ y, ENNReal.ofReal (V y ^ 2) ∂Q ≤ ENNReal.ofReal M := by
    have e (y : R) : liminf (fun n : ℕ => ENNReal.ofReal (min (V y ^ 2) (n : ℝ))) atTop =
        ENNReal.ofReal (V y ^ 2) := by
      refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ⌈V y ^ 2⌉₊] with n hn
      rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]
    simp only [← e]
    refine (lintegral_liminf_le' fun n =>
      ((mV.pow_const 2).min aemeasurable_const).ennreal_ofReal).trans ?_
    exact (liminf_le_liminf (.of_forall part)).trans (liminf_const _).le
  rw [memLp_two_iff_integrable_sq mV.aestronglyMeasurable]
  refine ⟨(mV.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => sq_nonneg _)]
  exact full.trans_lt ENNReal.ofReal_lt_top

/-- **Convergence in law with bounded second moments gives convergence of the means.** -/
theorem mean_limit [l.NeBot] (h : TendstoInDistribution W l V (fun _ => P) Q) {M : ℝ}
    (hW : ∀ᶠ i in l, MemLp (W i) 2 P ∧ ∫ ω, W i ω ^ 2 ∂P ≤ M) :
    MemLp V 2 Q ∧ Tendsto (fun i => ∫ ω, W i ω ∂P) l (𝓝 (∫ y, V y ∂Q)) := by
  have hV := limit_memLp h hW
  refine ⟨hV, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  set A := |M| + ∫ y, V y ^ 2 ∂Q with hA
  have A0 : 0 ≤ A := add_nonneg (abs_nonneg _) (integral_nonneg fun y => sq_nonneg _)
  set K := 2 * (A + 1) / ε with hKdef
  have hK : 0 < K := by positivity
  have small : A / K < ε / 2 := by
    rw [div_lt_iff₀ hK, hKdef]
    field_simp
    linarith
  have mid := Metric.tendsto_nhds.1 (test h (clip_continuous K) (clip_le hK.le)) (ε / 2)
    (by positivity)
  filter_upwards [hW, mid] with i hi hm
  rw [Real.dist_eq] at hm ⊢
  have e1 := mean_error hi.1 hK
  have e2 := mean_error hV hK
  have e3 : (∫ ω, W i ω ^ 2 ∂P) / K ≤ |M| / K :=
    div_le_div_of_nonneg_right (hi.2.trans (le_abs_self M)) hK.le
  have e4 : A / K = |M| / K + (∫ y, V y ^ 2 ∂Q) / K := by rw [hA, add_div]
  rw [abs_le] at e1 e2
  rw [abs_lt] at hm ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hm.1, hm.2]

end TetrominoDeposition.Goe.VarianceMoments
