/-
Le Chen. A limit of time averages of random pinned profiles. If the mean gradients at all
bonds are bounded by one constant at all ages, the averaged laws are tight (Markov at each
bond, with a summable error) and a subsequence converges. Second clause of `ZeroStationary`.
Book, Chapter 14, proof of L:power-invariant, Step 2.
-/
module

public import TetrominoDeposition.Mix.ZeroGradient
import TetrominoDeposition.Speed.SlopeLimitExists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter BoundedContinuousFunction
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical (Counts Time Profile)
open Speed (grad)

section Averages

variable {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
  (Q : ℝ → S → Profile ℝ)

/-- The law of the profile at a uniform age in [0,T]. -/
def average (T : ℝ) : Measure (Profile ℝ) :=
  ENNReal.ofReal T⁻¹ • ((volume.restrict (Icc 0 T)).prod P).map fun z => Q z.1 z.2

variable {P Q}

lemma average_prob (hm : ∀ T, AEMeasurable (fun z : ℝ × S => Q z.1 z.2)
    ((volume.restrict (Icc 0 T)).prod P)) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (average P Q T) := by
  constructor
  rw [average, smul_apply, Measure.map_apply_of_aemeasurable (hm T) MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Real.volume_Icc, measure_univ, mul_one, sub_zero, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hT.le), inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one]

lemma average_integral (hm : ∀ T, AEMeasurable (fun z : ℝ × S => Q z.1 z.2)
    ((volume.restrict (Icc 0 T)).prod P)) {T : ℝ} (hT : 0 < T) {φ : Profile ℝ → ℝ}
    (hφ : Measurable φ) {M : ℝ} (hM : ∀ p, |φ p| ≤ M) :
    IntegrableOn (fun t => ∫ ω, φ (Q t ω) ∂P) (Icc 0 T) ∧
      ∫ p, φ p ∂average P Q T = (∫ t in Icc 0 T, ∫ ω, φ (Q t ω) ∂P) / T := by
  have hint : Integrable (fun z : ℝ × S => φ (Q z.1 z.2)) ((volume.restrict (Icc 0 T)).prod P) :=
    Integrable.of_bound (hφ.comp_aemeasurable (hm T)).aestronglyMeasurable M
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hM _)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [average, integral_smul_measure, integral_map (hm T) hφ.aestronglyMeasurable,
    integral_prod _ hint, ENNReal.toReal_ofReal (inv_nonneg.2 hT.le), smul_eq_mul,
    inv_mul_eq_div]

lemma average_le (hm : ∀ T, AEMeasurable (fun z : ℝ × S => Q z.1 z.2)
    ((volume.restrict (Icc 0 T)).prod P)) {T : ℝ} (hT : 0 < T) {φ : Profile ℝ → ℝ≥0∞}
    (hφ : Measurable φ) {b : ℝ≥0∞} (hb : ∀ t, 0 ≤ t → ∫⁻ ω, φ (Q t ω) ∂P ≤ b) :
    ∫⁻ p, φ p ∂average P Q T ≤ b := by
  rw [average, lintegral_smul_measure, lintegral_map' hφ.aemeasurable (hm T),
    lintegral_prod (fun z : ℝ × S => φ (Q z.1 z.2)) (hφ.comp_aemeasurable (hm T)), smul_eq_mul]
  calc _ ≤ ENNReal.ofReal T⁻¹ * ∫⁻ _ in Icc 0 T, b := by
        gcongr ENNReal.ofReal T⁻¹ * ?_
        exact setLIntegral_mono' measurableSet_Icc fun t ht => hb t ht.1
    _ = b := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm b, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hT.le), inv_mul_cancel₀ hT.ne', ENNReal.ofReal_one,
          one_mul]

/-- The averaged laws are tight, uniformly in the length of the average. -/
theorem average_tight (hm : ∀ T, AEMeasurable (fun z : ℝ × S => Q z.1 z.2)
    ((volume.restrict (Icc 0 T)).prod P)) (h0 : ∀ t ω, Q t ω 0 = 0) {B : ℝ≥0}
    (hB : ∀ t, 0 ≤ t → ∀ j, ∫⁻ ω, ‖grad (Q t ω) j‖ₑ ∂P ≤ B) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set (Profile ℝ), IsCompact K ∧ ∀ T, 0 < T → average P Q T Kᶜ ≤ ε := by
  obtain ⟨e,he,hs⟩ := ENNReal.exists_pos_sum_of_countable hε ℤ
  let l : ℤ → ℝ≥0 := fun j => (B + 1) / e j
  have hl (j : ℤ) : 0 < l j := div_pos (by positivity) (he j)
  let b : ℕ → ℝ := fun k => l k + l (-k)
  have hb (j : ℤ) : (l j : ℝ) ≤ b j.natAbs := by
    have h₁ := (l j.natAbs).coe_nonneg
    have h₂ := (l (-j.natAbs)).coe_nonneg
    simp only [b]
    rcases Int.natAbs_eq j with h | h
    · have := congrArg (fun i => (l i : ℝ)) h
      linarith
    · have := congrArg (fun i => (l i : ℝ)) h
      linarith
  have mg (j : ℤ) : Measurable fun p : Profile ℝ => grad p j :=
    (measurable_pi_apply (j+1)).sub (measurable_pi_apply j)
  refine ⟨Speed.boxSet b, Speed.boxSet_compact fun k => by positivity, fun T hT => ?_⟩
  have sub : (Speed.boxSet b)ᶜ ⊆ {p | p 0 ≠ 0} ∪ ⋃ j : ℤ, {p | (l j : ℝ≥0∞) ≤ ‖grad p j‖ₑ} := by
    intro p hp
    by_contra hn
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le, ne_eq,
      not_not] at hn
    refine hp ⟨hn.1, mem_iInter.2 fun j => ?_⟩
    have := hn.2 j
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
      Real.norm_eq_abs] at this
    exact this.le.trans (hb j)
  have pin : average P Q T {p | p 0 ≠ 0} = 0 := by
    have ms : MeasurableSet {p : Profile ℝ | p 0 ≠ 0} :=
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).compl
    rw [average, smul_apply, Measure.map_apply_of_aemeasurable (hm T) ms]
    have : (fun z : ℝ × S => Q z.1 z.2) ⁻¹' {p | p 0 ≠ 0} = ∅ := by
      ext z
      simp [h0]
    rw [this, measure_empty, smul_zero]
  have mark (j : ℤ) : average P Q T {p | (l j : ℝ≥0∞) ≤ ‖grad p j‖ₑ} ≤ e j := by
    have a := mul_meas_ge_le_lintegral (μ := average P Q T) (mg j).eNorm (l j : ℝ≥0∞)
    have c := a.trans (average_le hm hT (mg j).eNorm fun t ht => hB t ht j)
    have hl' : (l j : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hl j).ne'
    calc _ ≤ (B : ℝ≥0∞) / l j := by
          rw [ENNReal.le_div_iff_mul_le (.inl hl') (.inl ENNReal.coe_ne_top), mul_comm]
          exact c
      _ ≤ e j := by
          rw [← ENNReal.coe_div (hl j).ne', ENNReal.coe_le_coe, div_le_iff₀ (hl j)]
          simp only [l]
          rw [mul_div_cancel₀ _ (he j).ne']
          exact le_add_of_nonneg_right zero_le_one
  calc average P Q T (Speed.boxSet b)ᶜ
      ≤ average P Q T {p | p 0 ≠ 0} + average P Q T (⋃ j : ℤ, {p | (l j : ℝ≥0∞) ≤ ‖grad p j‖ₑ}) :=
        (measure_mono sub).trans (measure_union_le _ _)
    _ ≤ 0 + ∑' j, (e j : ℝ≥0∞) := by
        rw [pin]
        gcongr
        exact (measure_iUnion_le _).trans (tsum_le_tsum mark)
    _ ≤ ε := by rw [zero_add]; exact hs.le

/-- A subsequential limit of the averaged laws exists, and it is pinned. -/
theorem average_limit (hm : ∀ T, AEMeasurable (fun z : ℝ × S => Q z.1 z.2)
    ((volume.restrict (Icc 0 T)).prod P)) (h0 : ∀ t ω, Q t ω 0 = 0) {B : ℝ≥0}
    (hB : ∀ t, 0 ≤ t → ∀ j, ∫⁻ ω, ‖grad (Q t ω) j‖ₑ ∂P ≤ B) :
    ∃ μ : Measure (Profile ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, p 0 = 0) ∧
      ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
        ∀ F : Profile ℝ → ℝ, Continuous F → (∃ M : ℝ, ∀ p, |F p| ≤ M) →
          (∀ n, IntegrableOn (fun t => ∫ ω, F (Q t ω) ∂P) (Icc 0 (T n))) ∧
          Tendsto (fun n => (∫ t in Icc 0 (T n), ∫ ω, F (Q t ω) ∂P) / T n) atTop
            (𝓝 (∫ p, F p ∂μ)) := by
  let a : ℕ → ProbabilityMeasure (Profile ℝ) := fun n =>
    ⟨average P Q ((n : ℝ) + 1), average_prob hm (by positivity)⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (Profile ℝ)) : Measure (Profile ℝ)) |
      μ ∈ range a} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K,hK,hb⟩ := average_tight hm h0 hB hε.ne'
    refine ⟨K,hK,?_⟩
    rintro μ ⟨ν,⟨n,rfl⟩,rfl⟩
    exact hb _ (by positivity)
  obtain ⟨μ,-,φ,hφ,hlim⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
  let T : ℕ → ℝ := fun k => (φ k : ℝ) + 1
  have hT (k : ℕ) : 0 < T k := by positivity
  have hTt : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have lim (F : Profile ℝ → ℝ) (hF : Continuous F) (M : ℝ) (hM : ∀ p, |F p| ≤ M) :
      Tendsto (fun n => (∫ t in Icc 0 (T n), ∫ ω, F (Q t ω) ∂P) / T n) atTop
        (𝓝 (∫ p, F p ∂(μ : Measure (Profile ℝ)))) :=
    (hint (Speed.bddOf F hF M hM)).congr fun k =>
      (average_integral hm (hT k) hF.measurable hM).2
  refine ⟨μ,inferInstance,?_,T,hT,hTt,fun F hF hb => ?_⟩
  · let F : Profile ℝ → ℝ := fun p => min 1 |p 0|
    have hc : Continuous F := continuous_const.min (continuous_abs.comp (continuous_apply 0))
    have hn (p : Profile ℝ) : 0 ≤ F p := le_min zero_le_one (abs_nonneg _)
    have hb (p : Profile ℝ) : |F p| ≤ 1 := by
      rw [abs_of_nonneg (hn p)]; exact min_le_left _ _
    have hν : ∫ p, F p ∂(μ : Measure (Profile ℝ)) = 0 := by
      refine tendsto_nhds_unique (lim F hc 1 hb) (tendsto_const_nhds.congr fun k => ?_)
      simp [F, h0]
    have hae := (integral_eq_zero_iff_of_nonneg hn (Integrable.of_bound
      hc.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hb p))).1 hν
    filter_upwards [hae] with p hp
    simp only [F, Pi.zero_apply] at hp
    rcases min_choice (1 : ℝ) |p 0| with h | h
    · rw [h] at hp; norm_num at hp
    · rw [h] at hp; exact abs_eq_zero.1 hp
  · obtain ⟨M,hM⟩ := hb
    exact ⟨fun n => (average_integral hm (hT n) hF.measurable hM).1, lim F hF M hM⟩

end Averages

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise}

/-- The second clause of `ZeroStationary`: a local limit exists at every slope. -/
theorem zero_limit (h : BrownianClocks P N W) {g : ℝ → ℝ} (hg : ZeroScore.IsSpeed 0 g) (v : ℝ) :
    ∃ μ, SlopeLimit P N W v μ := by
  let Q : ℝ → S → Profile ℝ := fun t ω => Ages.repin (evolveAt (N ω) (W ω) v t 0)
  have hm (T : ℝ) : AEMeasurable (fun z : ℝ × S => Q z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod P) :=
    repin_joint (h.1.1.comp measurable_snd) (h.2.1.comp measurable_snd) measurable_const
      measurable_fst (Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)) v
  have hB (t : ℝ) (j : ℤ) : ∫⁻ ω, ‖grad (Q t ω) j‖ₑ ∂P ≤ (4 * g v + 2 * |v|).toNNReal := by
    obtain ⟨hi,hb⟩ := zero_gradient h hg v t j
    have e (ω : S) : grad (Q t ω) j =
        evolveAt (N ω) (W ω) v t 0 (j+1) - evolveAt (N ω) (W ω) v t 0 j := by
      simp only [grad, Q, Ages.repin]
      ring
    simp only [e]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
    exact ENNReal.ofReal_le_ofReal hb
  obtain ⟨μ,h₁,h₂,T,hT,hTt,lim⟩ := average_limit (P := P) (Q := Q) hm
    (fun t ω => by simp [Q, Ages.repin]) fun t _ j => hB t j
  exact ⟨μ,h₁,h₂,T,hT,hTt,fun F hF hb _ => lim F hF hb⟩

end TetrominoDeposition.Mix.ZeroRays
