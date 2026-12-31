/-
Le Chen. The mean size of the centred score at the Brownian endpoint is continuous in the
duration. At a fixed time there is almost surely no ring and the noise is continuous. The
exponential moments give uniform integrability.
-/
module

public import TetrominoDeposition.Mix.ZeroRaysTarget
public import TetrominoDeposition.Mix.NoiseExists
public import TetrominoDeposition.Mix.ZeroTails.Moments
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroPaths

open Graphical (Counts Time good regular ring)
open ZeroRays Frac

/-- With bounded second moments, convergence almost surely gives convergence of the mean size. -/
lemma size_tendsto {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {X : Time → S → ℝ} {s₀ : Time} {M : ℝ} (hX : ∀ s, Integrable (X s) P)
    (hM : ∀ᶠ s in 𝓝 s₀, Integrable (fun ω => X s ω ^ 2) P ∧ ∫ ω, X s ω ^ 2 ∂P ≤ M)
    (lim : ∀ᵐ ω ∂P, Tendsto (fun s => X s ω) (𝓝 s₀) (𝓝 (X s₀ ω))) :
    Tendsto (fun s => ∫ ω, |X s ω| ∂P) (𝓝 s₀) (𝓝 (∫ ω, |X s₀ ω| ∂P)) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => sq_nonneg _).trans hM.self_of_nhds.2
  have cut (s : Time) (K : ℝ) (hK : 0 < K) : Integrable (fun ω => min |X s ω| K) P :=
    (hX s).abs.inf (integrable_const K)
  have low (s : Time) (K : ℝ) (hK : 0 < K) :
      ∫ ω, min |X s ω| K ∂P ≤ ∫ ω, |X s ω| ∂P :=
    integral_mono (cut s K hK) (hX s).abs fun ω => min_le_left _ _
  have up (s : Time) (K : ℝ) (hK : 0 < K) (hs : Integrable (fun ω => X s ω ^ 2) P ∧
      ∫ ω, X s ω ^ 2 ∂P ≤ M) : ∫ ω, |X s ω| ∂P ≤ ∫ ω, min |X s ω| K ∂P + M / K := by
    calc _ ≤ ∫ ω, (min |X s ω| K + X s ω ^ 2 / K) ∂P := by
          refine integral_mono (hX s).abs ((cut s K hK).add (hs.1.div_const K)) fun ω => ?_
          have h0 := abs_nonneg (X s ω)
          rcases le_total |X s ω| K with h | h
          · simp only [min_eq_left h]
            exact le_add_of_nonneg_right (by positivity)
          · simp only [min_eq_right h]
            have : |X s ω| ≤ X s ω ^ 2 / K := by
              rw [le_div_iff₀ hK, ← sq_abs, sq]
              exact mul_le_mul_of_nonneg_left h h0
            linarith
      _ = ∫ ω, min |X s ω| K ∂P + (∫ ω, X s ω ^ 2 ∂P) / K := by
          rw [integral_add (cut s K hK) (hs.1.div_const K), integral_div]
      _ ≤ _ := by gcongr; exact hs.2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K := 3 * M / ε + 1
  have hK : 0 < K := by positivity
  have hMK : M / K < ε / 3 := by
    rw [div_lt_iff₀ hK]
    have : ε / 3 * K = M + ε / 3 := by simp only [K]; field_simp
    linarith
  have ht : Tendsto (fun s => ∫ ω, min |X s ω| K ∂P) (𝓝 s₀) (𝓝 (∫ ω, min |X s₀ ω| K ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (.of_forall fun s => (cut s K hK).aestronglyMeasurable) (.of_forall fun s => .of_forall
        fun ω => ?_) (integrable_const K) ?_
    · rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hK.le)]
      exact min_le_right _ _
    · filter_upwards [lim] with ω h
      exact h.abs.min tendsto_const_nhds
  filter_upwards [hM, Metric.tendsto_nhds.mp ht (ε / 3) (by positivity)] with s hs hd
  rw [Real.dist_eq, abs_lt] at *
  have := low s K hK
  have := low s₀ K hK
  have := up s K hK hs
  have := up s₀ K hK hM.self_of_nhds
  constructor <;> linarith

/-- Without a ring at s the count is constant near s. -/
lemma count_near {n : Counts} (hn : regular n) {x : ℤ} {s : Time} (hq : ¬ ring n x s) :
    ∀ᶠ t in 𝓝 s, n x t = n x s := by
  have hc : ContinuousAt (n x) s := by
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, (hn x).2.2.1.isRightContinuous s⟩
    rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h0 | h0
    · have : Iio s = ∅ := by rw [← h0]; exact Iio_bot
      simp [ContinuousWithinAt, this]
    · have he : leftLim (n x) s = n x s :=
        le_antisymm ((hn x).2.1.leftLim_le le_rfl) (not_lt.mp fun h => hq ⟨h0, h⟩)
      have := (hn x).2.1.tendsto_leftLim s
      rwa [he] at this
  exact hc.eventually (p := fun k => k = n x s) (by rw [nhds_discrete]; exact eventually_pure.mpr rfl)

/-- Without a ring at s the score is continuous at s. -/
lemma straight_near {n : Counts} (hn : good n) {w : Noise} (hw : ∀ i, IsCadlag (w i)) {v : ℝ}
    {s : Time} (hq : ¬ ring n 0 s) (hc : Continuous (w 0)) :
    Tendsto (fun t => straight n w v 0 0 t) (𝓝 s) (𝓝 (straight n w v 0 0 s)) := by
  obtain ⟨U,_,hU⟩ := noiseConstruction 0
  obtain ⟨hp,_,form⟩ := hU n hn w hw (fun i => v * i)
  let h := U (n,w,fun i => v * i)
  have e (t : Time) : straight n w v 0 0 t = h 0 t := by
    refine Eq.trans ?_ (form 0 t bot_le 0).2.csSup_eq
    rw [straight]
    congr 1
    refine image_congr fun p _ => ?_
    rw [(hp _).1]
    push_cast
    ring
  have hl : Tendsto (fun t => h 0 s + (w 0 t - w 0 s)) (𝓝 s) (𝓝 (h 0 s)) := by
    simpa using ((hc.tendsto s).sub_const (w 0 s)).const_add (h 0 s)
  simp only [e]
  refine hl.congr' ?_
  filter_upwards [count_near hn.1 hq] with t ht
  rcases le_total s t with hst | hts
  · linarith [(hp 0).2.2.1 s t hst ht.symm]
  · linarith [(hp 0).2.2.1 t s hts ht]

/-- A second moment from two exponential moments. -/
lemma square_exp (θ x : ℝ) : (θ * x) ^ 2 ≤ 2 * (Real.exp (θ * x) + Real.exp (-θ * x)) := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg (θ * x))
  rw [sq_abs] at h
  have h1 : Real.exp |θ * x| ≤ Real.exp (θ * x) + Real.exp (-θ * x) := by
    rw [neg_mul]
    rcases abs_cases (θ * x) with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;>
      linarith [Real.exp_pos (θ * x), Real.exp_pos (-(θ * x))]
  linarith [abs_nonneg (θ * x)]

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise}

/-- The second moment of the centred score is bounded for durations up to σ. -/
lemma square_bound (h : BrownianClocks P N W) (g b : ℝ) (σ : ℝ) (hσ : 0 ≤ σ) :
    ∃ M : ℝ, ∀ s : Time, (s : ℝ) ≤ σ →
      Integrable (fun ω => (straight (N ω) (W ω) b 0 0 s - s * g) ^ 2) P ∧
      ∫ ω, (straight (N ω) (W ω) b 0 0 s - s * g) ^ 2 ∂P ≤ M := by
  have hm := ZeroTails.mix h
  have hU : (0:ℝ) ≤ |b| := abs_nonneg b
  let G := stickyGain |b|
  have hG : 0 < G := by simp only [G, stickyGain]; positivity
  let θ : ℝ := 1 / (2 * G)
  have hθ : 0 < θ := by positivity
  let m := mixMean 0 b
  let A := |m 0| + (G + |g|) * σ
  let E := Real.exp ((1 + G ^ 2) * θ ^ 2 * σ)
  refine ⟨2 * (2 / θ ^ 2 * (E + E)) + 2 * A ^ 2, fun s hs => ?_⟩
  let X := fun ω => straight (N ω) (W ω) b 0 0 s
  have hX : Integrable X P := ZeroTails.straight_int h b 0 s
  have hex (η : ℝ) (hη : |η| ≤ 1 / (2 * stickyGain |b|)) (he : η ^ 2 = θ ^ 2) :
      Integrable (fun ω => Real.exp (η * (X ω - m s))) P ∧
        ∫ ω, Real.exp (η * (X ω - m s)) ∂P ≤ E := by
    have := ZeroScore.exp_mean |b| hU hm le_rfl 0 s hη
    simp only [← ZeroTails.straight_value] at this
    refine ⟨this.1, this.2.trans (Real.exp_le_exp.mpr ?_)⟩
    rw [he]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨i₁, e₁⟩ := hex θ (abs_of_pos hθ).le rfl
  obtain ⟨i₂, e₂⟩ := hex (-θ) (by rw [abs_neg]; exact (abs_of_pos hθ).le) (neg_sq θ)
  have hA : |m s - s * g| ≤ A := by
    have a := ZeroScore.mean_step |b| hU 0 (v := b) le_rfl (show (0 : Time) ≤ s from bot_le)
    have a₁ : 0 ≤ m s - m 0 := a.1
    have a₂ : m s - m 0 ≤ G * s := by simpa using a.2
    have c : |(s:ℝ) * g| ≤ |g| * σ := by
      rw [abs_mul, NNReal.abs_eq, mul_comm]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg g)
    have d : G * s ≤ G * σ := mul_le_mul_of_nonneg_left hs hG.le
    simp only [A, add_mul]
    rw [abs_le]
    have := abs_le.mp c
    have := neg_abs_le (m 0)
    have := le_abs_self (m 0)
    have : 0 ≤ G * σ := by positivity
    constructor <;> linarith
  let R := fun ω => 2 * (2 / θ ^ 2 *
    (Real.exp (θ * (X ω - m s)) + Real.exp (-θ * (X ω - m s)))) + 2 * A ^ 2
  have hR : Integrable R P := (((i₁.add i₂).const_mul _).const_mul _).add (integrable_const _)
  have hle (ω : S) : (X ω - s * g) ^ 2 ≤ R ω := by
    have a := square_exp θ (X ω - m s)
    have c : (X ω - m s) ^ 2 ≤ 2 / θ ^ 2 *
        (Real.exp (θ * (X ω - m s)) + Real.exp (-θ * (X ω - m s))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [mul_pow] at a
      linarith
    have d : (m s - s * g) ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hA 2
    simp only [R]
    nlinarith [sq_nonneg ((X ω - m s) - (m s - s * g))]
  have hi : Integrable (fun ω => (X ω - s * g) ^ 2) P :=
    hR.mono' ((hX.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  refine ⟨hi, (integral_mono hi hR hle).trans ?_⟩
  simp only [R]
  have j : Integrable (fun ω => Real.exp (θ * (X ω - m s)) + Real.exp (-θ * (X ω - m s))) P :=
    i₁.add i₂
  rw [integral_add ((j.const_mul _).const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_add i₁ i₂]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

/-- **The mean size E|Z_s| is continuous in the duration.** -/
theorem mean_continuous (h : BrownianClocks P N W) (g : ℝ → ℝ) (b : ℝ) :
    ContinuousOn (scoreMean g P N W b) (Ici 0) := by
  have key : Continuous fun s : Time => ∫ ω, |straight (N ω) (W ω) b 0 0 s - s * g b| ∂P := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    obtain ⟨M, hM⟩ := square_bound h (g b) b (s + 1) (by positivity)
    refine size_tendsto (X := fun s ω => straight (N ω) (W ω) b 0 0 s - s * g b) (M := M)
      (fun t => (ZeroTails.straight_int h b 0 t).sub (integrable_const _)) ?_ ?_
    · have : ∀ᶠ t : Time in 𝓝 s, (t : ℝ) < s + 1 :=
        NNReal.continuous_coe.continuousAt.eventually_lt continuousAt_const (by linarith)
      filter_upwards [this] with t ht using hM t ht.le
    · filter_upwards [ZeroTails.paths_good h, Cell.quiet_at h.1 0 s, (h.2.2.2.2 0).cont]
        with ω hg hq hc
      exact (straight_near hg.1 hg.2 hq hc).sub
        ((NNReal.continuous_coe.tendsto s).mul_const (g b))
  refine (key.comp continuous_real_toNNReal).continuousOn.congr fun s hs => ?_
  simp only [scoreMean, comp_apply, Real.coe_toNNReal s hs]

end TetrominoDeposition.Mix.ZeroPaths
