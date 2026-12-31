/-
Le Chen. Proof of `PathSum`, step 2: the noise does not jump at a fixed time, and its increments
over the pieces of a partition, each at its own site, have a product of exponential moments.
-/
module

public import TetrominoDeposition.Mix.CentredNoise
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v : ℝ}

omit [IsProbabilityMeasure P] in
lemma noise_value (h : StickyNoise P N W) (i : ℤ) (t : Time) : Measurable fun ω => W ω i t :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp h.measurable)

omit [IsProbabilityMeasure P] in
/-- No jump at a fixed time. -/
lemma noise_left (h : CentredNoise v P N W) (i : ℤ) (s : Time) :
    ∀ᵐ ω ∂P, leftLim (W ω i) s = W ω i s := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ae_of_all _ fun ω => leftLim_eq_of_isBot fun _ => bot_le
  have hs : 0 < s := pos_iff_ne_zero.mpr hs
  obtain ⟨σ,-,hσ,hl⟩ := exists_seq_strictMono_tendsto' hs
  have hl' : Tendsto σ atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun m => (hσ m).2⟩
  let f : ℕ → Ω → ℝ≥0∞ := fun m ω => ENNReal.ofReal ((W ω i s - W ω i (σ m)) ^ 2)
  have hf (m : ℕ) : Measurable (f m) :=
    (((noise_value h.toStickyNoise i s).sub (noise_value h.toStickyNoise i (σ m))).pow_const
      2).ennreal_ofReal
  have hm (m : ℕ) : ∫⁻ ω, f m ω ∂P = ENNReal.ofReal (v * ((s : ℝ) - σ m)) := by
    rw [← h.second i (σ m) s (hσ m).2.le, ofReal_integral_eq_lintegral_ofReal
      (h.square i (σ m) s (hσ m).2.le).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  have h0 : Tendsto (fun m => ∫⁻ ω, f m ω ∂P) atTop (𝓝 0) := by
    simp only [hm]
    have : Tendsto (fun m => v * ((s : ℝ) - σ m)) atTop (𝓝 (v * ((s : ℝ) - s))) :=
      (tendsto_const_nhds.sub ((NNReal.continuous_coe.tendsto s).comp hl)).const_mul v
    rw [sub_self, mul_zero] at this
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rwa [ENNReal.ofReal_zero] at h
  have hz : ∫⁻ ω, liminf (fun m => f m ω) atTop ∂P = 0 :=
    le_antisymm ((lintegral_liminf_le hf).trans_eq h0.liminf_eq) bot_le
  have hz := (lintegral_eq_zero_iff (Measurable.liminf hf)).mp hz
  filter_upwards [hz, h.cadlag] with ω hω hc
  have hlim : Tendsto (fun m => f m ω) atTop
      (𝓝 (ENNReal.ofReal ((W ω i s - leftLim (W ω i) s) ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.sub (((hc i).tendsto_nhdsLT_leftLim s).comp hl')).pow 2)
  rw [hlim.liminf_eq] at hω
  have hω : (W ω i s - leftLim (W ω i) s) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
  have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hω (sq_nonneg _))
  linarith

omit [IsProbabilityMeasure P] in
/-- The increments over the steps of one time sequence, all sites together, are independent. -/
lemma noise_grid (h : StickyNoise P N W) {τ : ℕ → Time} (hτ : Monotone τ) (i : ℕ → ℤ) :
    iIndepFun (fun m ω => W ω (i m) (τ (m+1)) - W ω (i m) (τ m)) P := by
  let X : ℤ → ℕ → Ω → ℝ := fun j m ω => W ω j (τ (m+1)) - W ω j (τ m)
  have hX : iIndepFun (fun (p : ℤ × ℕ) ω => X p.1 p.2 ω) P := by
    refine iIndepFun_uncurry' (fun j m => (noise_value h j _).sub (noise_value h j _)) ?_
      fun j => (h.increments j).nat hτ
    exact h.sites.comp (fun _ (f : Time → ℝ) m => f (τ (m+1)) - f (τ m)) fun _ =>
      Measurable.of_eval fun m => (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact hX.precomp (g := fun m => (i m,m)) fun m m' he => congrArg Prod.snd he

omit [IsProbabilityMeasure P] in
/-- One exponent for the whole partition: the rate times the total length. -/
lemma noise_tiles (h : CentredNoise v P N W) {τ : ℕ → Time} (hτ : Monotone τ) (i : ℕ → ℤ)
    (K : ℕ) (θ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ∑ m ∈ Finset.range K,
      (W ω (i m) (τ (m+1)) - W ω (i m) (τ m)))) ∂P ≤
      ENNReal.ofReal (Real.exp (((τ K : ℝ) - τ 0) * (θ ^ 2 * Real.exp |θ| / 2))) := by
  let D : ℕ → Ω → ℝ := fun m ω => W ω (i m) (τ (m+1)) - W ω (i m) (τ m)
  have hD (m : ℕ) : Measurable (D m) :=
    (noise_value h.toStickyNoise _ _).sub (noise_value h.toStickyNoise _ _)
  let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (θ * x))
  have hφ : Measurable φ := by fun_prop
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (θ * ∑ m ∈ Finset.range K, D m ω)) =
      ∏ m ∈ Finset.range K, φ (D m ω) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ∑ m ∈ Finset.range K, D m ω)) ∂P ≤ _
  simp only [he]
  have hi : iIndepFun (fun m ω => φ (D m ω)) P :=
    (noise_grid h.toStickyNoise hτ i).comp (fun _ => φ) fun _ => hφ
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi fun m => hφ.comp (hD m),
    ← Finset.sum_range_sub (fun m => (τ m : ℝ)) K, Finset.sum_mul, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun m _ => ?_
  obtain ⟨h1,h2⟩ := h.moments (i m) (τ m) (τ (m+1)) (hτ m.le_succ) θ
  have hp : 0 ≤ᵐ[P] fun ω => Real.exp (θ * D m ω) := ae_of_all _ fun _ => (Real.exp_pos _).le
  exact (ofReal_integral_eq_lintegral_ofReal h1 hp).symm.le.trans (ENNReal.ofReal_le_ofReal h2)

end TetrominoDeposition.Mix
