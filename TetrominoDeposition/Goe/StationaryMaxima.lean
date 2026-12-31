/-
Le Chen. For L:goe-stationary: a law on finitely many real coordinates is determined by the
expected maxima of the coordinates minus given offers and zero, and convergence of these
expectations gives convergence in law. Differences of two such maxima are bounded, so no
uniform integrability is used. No model. Book, Chapter 18.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal BoundedContinuousFunction

namespace TetrominoDeposition.Goe.Scaling

variable {ι : Type*} [Fintype ι]

/-- The maximum of zero and all v j - a j. -/
def maxOver (a v : ι → ℝ) : ℝ := ((Finset.univ.sup fun j => (v j - a j).toNNReal : ℝ≥0) : ℝ)

lemma over_nonneg (a v : ι → ℝ) : 0 ≤ maxOver a v := NNReal.coe_nonneg _

lemma le_over (a v : ι → ℝ) (j : ι) : v j - a j ≤ maxOver a v :=
  (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j => (v j - a j).toNNReal) (Finset.mem_univ j)))

lemma over_le {a v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, v j - a j ≤ c) : maxOver a v ≤ c := by
  lift c to ℝ≥0 using hc
  exact NNReal.coe_le_coe.2 (Finset.sup_le fun j _ => Real.toNNReal_le_iff_le_coe.2 (h j))

lemma over_continuous (a : ι → ℝ) : Continuous (maxOver a) :=
  NNReal.continuous_coe.comp (Continuous.finset_sup_apply fun j _ =>
    continuous_real_toNNReal.comp ((continuous_apply j).sub continuous_const))

/-- The change of the maximum when all offers decrease by h. -/
def offerGain (a : ι → ℝ) (h : ℝ) (v : ι → ℝ) : ℝ := maxOver (fun j => a j - h) v - maxOver a v

lemma gain_continuous (a : ι → ℝ) (h : ℝ) : Continuous (offerGain a h) :=
  (over_continuous _).sub (over_continuous _)

lemma gain_bounds (a : ι → ℝ) {h : ℝ} (hh : 0 ≤ h) (v : ι → ℝ) :
    0 ≤ offerGain a h v ∧ offerGain a h v ≤ h := by
  have h1 : maxOver a v ≤ maxOver (fun j => a j - h) v := over_le (over_nonneg _ _) fun j => by
    have := le_over (fun j => a j - h) v j
    linarith
  have h2 : maxOver (fun j => a j - h) v ≤ maxOver a v + h :=
    over_le (add_nonneg (over_nonneg _ _) hh) fun j => by have := le_over a v j; linarith
  unfold offerGain
  constructor <;> linarith

/-- The gain as a bounded continuous function. -/
def gainBdd (a : ι → ℝ) {h : ℝ} (hh : 0 ≤ h) : (ι → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (offerGain a h) (gain_continuous a h) h fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (gain_bounds a hh v).1]
    exact (gain_bounds a hh v).2

/-- The gain per unit tends to one if some coordinate reaches its offer, and to zero if none. -/
lemma gain_limit (a v : ι → ℝ) :
    Tendsto (fun n : ℕ => offerGain a (1 / ((n : ℝ) + 1)) v / (1 / ((n : ℝ) + 1))) atTop
      (𝓝 ((univ.pi fun j => Iio (a j))ᶜ.indicator 1 v)) := by
  have pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  by_cases hv : v ∈ univ.pi fun j => Iio (a j)
  · rw [indicator_of_notMem (by simpa using hv)]
    refine tendsto_const_nhds.congr' ?_
    have hv' : ∀ j, v j < a j := fun j => hv j (mem_univ j)
    have ev : ∀ᶠ n : ℕ in atTop, ∀ j, v j - (a j - 1 / ((n : ℝ) + 1)) ≤ 0 :=
      eventually_all.2 fun j =>
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (sub_pos.2 (hv' j)))).mono fun n hn => by linarith
    filter_upwards [ev] with n hn
    have e1 : maxOver (fun j => a j - 1 / ((n : ℝ) + 1)) v = 0 :=
      le_antisymm (over_le le_rfl hn) (over_nonneg _ _)
    have e2 : maxOver a v = 0 :=
      le_antisymm (over_le le_rfl fun j => by linarith [hv' j]) (over_nonneg _ _)
    rw [offerGain, e1, e2, sub_zero, zero_div]
  · rw [indicator_of_mem (by exact hv), Pi.one_apply]
    refine tendsto_const_nhds.congr fun n => ?_
    obtain ⟨j, hj⟩ : ∃ j, a j ≤ v j := by
      by_contra hn
      push Not at hn
      exact hv fun j _ => hn j
    have h1 := (gain_bounds a (pos n).le v).2
    have h2 : maxOver a v ≤ maxOver (fun j => a j - 1 / ((n : ℝ) + 1)) v - 1 / ((n : ℝ) + 1) := by
      refine over_le ?_ fun i => ?_
      · have := le_over (fun j => a j - 1 / ((n : ℝ) + 1)) v j
        linarith
      · have := le_over (fun j => a j - 1 / ((n : ℝ) + 1)) v i
        linarith
    have e : offerGain a (1 / ((n : ℝ) + 1)) v = 1 / ((n : ℝ) + 1) :=
      le_antisymm h1 (by unfold offerGain; linarith)
    rw [e, div_self (pos n).ne']

/-- The gains determine the law. -/
theorem law_of_gains {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (a : ι → ℝ) (h : ℝ), 0 < h →
      ∫ v, offerGain a h v ∂μ = ∫ v, offerGain a h v ∂ν) : μ = ν := by
  have pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have mb (a : ι → ℝ) : MeasurableSet (univ.pi fun j => Iio (a j)) :=
    MeasurableSet.univ_pi fun j => measurableSet_Iio
  have key (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (a : ι → ℝ) :
      Tendsto (fun n : ℕ => (∫ v, offerGain a (1 / ((n : ℝ) + 1)) v ∂ρ) / (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (ρ.real (univ.pi fun j => Iio (a j))ᶜ)) := by
    rw [← integral_indicator_one (mb a).compl]
    simp only [← integral_div]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((gain_continuous a _).div_const _).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun v => ?_) (.of_forall fun v => gain_limit a v)
    obtain ⟨h1, h2⟩ := gain_bounds a (pos n).le v
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h1 (pos n).le)]
    exact (div_le_one (pos n)).2 h2
  refine ext_of_generate_finite (univ.pi '' univ.pi fun _ : ι => range Iio) ?_
    (IsPiSystem.pi fun _ => isPiSystem_Iio) ?_ (by simp)
  · refine (generateFrom_eq_pi (fun _ => ?_) fun _ => ?_).symm
    · rw [← borel_eq_generateFrom_Iio]
      exact (BorelSpace.measurable_eq (α := ℝ)).symm
    · exact ⟨fun n : ℕ => Iio (n : ℝ), fun n => ⟨_, rfl⟩,
        iUnion_eq_univ_iff.2 fun x => exists_nat_gt x⟩
  · rintro _ ⟨s, hs, rfl⟩
    choose a ha using fun j => hs j (mem_univ j)
    obtain rfl : (fun j => Iio (a j)) = s := funext ha
    have e := tendsto_nhds_unique (key μ a)
      ((key ν a).congr fun n => by rw [h a _ (pos n)])
    rw [probReal_compl_eq_one_sub (mb a), probReal_compl_eq_one_sub (mb a)] at e
    exact (measureReal_eq_measureReal_iff).1 (by linarith)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Convergence from the gains.** The first moments of the coordinates are bounded. -/
theorem tendsto_of_gains {u : ℝ → Ω → ι → ℝ} {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hu : ∀ n, Measurable (u n)) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ j, Integrable (fun ω => u n ω j) μ ∧ ∫ ω, |u n ω j| ∂μ ≤ C)
    (hg : ∀ (a : ι → ℝ) (h : ℝ), 0 < h →
      Tendsto (fun n => ∫ ω, offerGain a h (u n ω) ∂μ) atTop (𝓝 (∫ v, offerGain a h v ∂ν))) :
    TendstoInDistribution u atTop id (fun _ => μ) ν := by
  refine ⟨fun n => (hu n).aemeasurable, aemeasurable_id, ?_⟩
  have pm (n : ℝ) : IsProbabilityMeasure (μ.map (u n)) :=
    (Measure.isProbabilityMeasure_map_iff (hu n).aemeasurable).2 inferInstance
  let L : ℝ → ProbabilityMeasure (ι → ℝ) := fun n => ⟨μ.map (u n), pm n⟩
  let N : ProbabilityMeasure (ι → ℝ) := ⟨ν, inferInstance⟩
  suffices h : Tendsto L atTop (𝓝 N) by
    have e : (ν.map id).toProbabilityMeasure = N := Subtype.ext Measure.map_id
    rw [e]
    exact h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hC
  let S : Set (ProbabilityMeasure (ι → ℝ)) := L '' Ici n₀
  have tight : IsTightMeasureSet
      {((ρ : ProbabilityMeasure (ι → ℝ)) : Measure (ι → ℝ)) | ρ ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨R, hR, hb⟩ : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal (Fintype.card ι * C / R) ≤ ε := by
      have t : Tendsto (fun R : ℝ => ENNReal.ofReal (Fintype.card ι * C / R)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal
          ((tendsto_const_nhds (x := (Fintype.card ι * C : ℝ))).div_atTop tendsto_id)
        simpa using this
      obtain ⟨R, h1, h2⟩ := ((eventually_gt_atTop 0).and (t.eventually (ge_mem_nhds hε))).exists
      exact ⟨R, h1, h2⟩
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    have mc : MeasurableSet (Metric.closedBall (0 : ι → ℝ) R)ᶜ :=
      Metric.isClosed_closedBall.measurableSet.compl
    change μ.map (u n) _ ≤ ε
    rw [Measure.map_apply (hu n) mc]
    have sub : u n ⁻¹' (Metric.closedBall (0 : ι → ℝ) R)ᶜ ⊆
        ⋃ j ∈ Finset.univ, {ω | R ≤ |u n ω j|} := fun ω hω => by
      by_contra hc
      simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_le] at hc
      exact hω (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hR.le).2 fun j =>
        (hc j (Finset.mem_univ j)).le))
    refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have each (j : ι) : μ {ω | R ≤ |u n ω j|} ≤ ENNReal.ofReal (C / R) := by
      obtain ⟨hi, hle⟩ := hn₀ n hn j
      have := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => abs_nonneg _) hi.abs R
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hR).2 (by linarith))
    refine (Finset.sum_le_sum fun j _ => each j).trans (le_trans (le_of_eq ?_) hb)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (isCompact_closure_of_isTightMeasureSet tight).tendsto_nhds_of_unique_mapClusterPt
    ((eventually_ge_atTop n₀).mono fun n hn => subset_closure ⟨n, hn, rfl⟩) fun ρ _ hρ => ?_
  obtain ⟨ρ, pρ⟩ := ρ
  refine Subtype.ext (law_of_gains fun a h hh => ?_)
  have ct : Continuous fun ρ : ProbabilityMeasure (ι → ℝ) =>
      ∫ v, offerGain a h v ∂(ρ : Measure _) :=
    continuous_iff_continuousAt.2 fun ρ =>
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id (gainBdd a hh.le)
  have c1 := hρ.continuousAt_comp ct.continuousAt
  have c2 : Tendsto ((fun ρ : ProbabilityMeasure (ι → ℝ) =>
      ∫ v, offerGain a h v ∂(ρ : Measure _)) ∘ L)
      atTop (𝓝 (∫ v, offerGain a h v ∂ν)) := (hg a h hh).congr fun n =>
    (integral_map (hu n).aemeasurable (gain_continuous a h).aestronglyMeasurable).symm
  exact eq_of_nhds_neBot (c1.neBot.mono (inf_le_inf_left _ c2))

end TetrominoDeposition.Goe.Scaling
