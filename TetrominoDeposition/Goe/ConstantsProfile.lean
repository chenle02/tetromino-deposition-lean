/-
Le Chen. For the constants of T:goe-flat: the differences of the heights from the flat start
converge in law, jointly at finitely many sites, to those of the stationary profile. That
determines the law of the profile and the variance per step D. Book, Chapter 1. The rate is
the comparison of recent clocks.
-/
module

public import TetrominoDeposition.Goe.ConstantsTarget
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.FlatScore
public import TetrominoDeposition.Cell.RecentClocksTarget
public import TetrominoDeposition.Endgame.TtOrderClosure
public import TetrominoDeposition.Gaussian.MixedTransferClosure.Flat
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

open Graphical Cell Endgame

universe u

/-- Convergence in law depends only on the laws of the sequence. -/
lemma tendsto_law_congr {ι Ω Ω' S E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {μ : Measure Ω} {μ' : Measure Ω'} {ρ : Measure S} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ρ] {X : ι → Ω → E} {Y : ι → Ω' → E}
    {Z : S → E} (h : TendstoInDistribution X l Z (fun _ => μ) ρ)
    (e : ∀ i, IdentDistrib (X i) (Y i) μ μ') :
    TendstoInDistribution Y l Z (fun _ => μ') ρ where
  forall_aemeasurable i := (e i).aemeasurable_snd
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    convert! h.tendsto using 2 with i
    simpa only [Measure.toProbabilityMeasure_inj] using (e i).map_eq.symm

/-- Means of absolute values that vanish at each coordinate give convergence in measure. -/
lemma tendstoInMeasure_of_coordinates {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {l : Filter ℝ≥0} {F : ℝ≥0 → Ω → J → ℝ}
    (hF : ∀ r, AEStronglyMeasurable (F r) μ)
    (hi : ∀ j, ∀ᶠ r in l, Integrable (fun ω => F r ω j) μ)
    (ht : ∀ j, Tendsto (fun r => ∫ ω, |F r ω j| ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ F l 0 := by
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have hs : Tendsto (fun r => ENNReal.ofReal (∑ j, ∫ ω, |F r ω j| ∂μ)) l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun j _ => ht j
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_all.2 hi] with r hr
  rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm, ← integral_finsetSum _ fun j _ => (hr j).abs,
    ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => (hr j).abs)
      (.of_forall fun ω => Finset.sum_nonneg fun j _ => abs_nonneg _)]
  swap
  · exact hF r
  refine lintegral_mono fun ω => ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun j _ => abs_nonneg _)).2 fun j => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |F r ω j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)

/-- A field that is zero at zero and whose steps vanish in mean vanishes in mean at every site. -/
lemma sites_of_steps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ℝ≥0}
    {E : ℝ≥0 → Ω → ℤ → ℝ} (h0 : ∀ r ω, E r ω 0 = 0)
    (hi : ∀ i, ∀ᶠ r in l, Integrable (fun ω => E r ω (i + 1) - E r ω i) μ)
    (ht : ∀ i, Tendsto (fun r => ∫ ω, |E r ω (i + 1) - E r ω i| ∂μ) l (𝓝 0)) (i : ℤ) :
    (∀ᶠ r in l, Integrable (fun ω => E r ω i) μ) ∧
      Tendsto (fun r => ∫ ω, |E r ω i| ∂μ) l (𝓝 0) := by
  have add {X Y : ℝ≥0 → Ω → ℝ} (a : ∀ᶠ r in l, Integrable (X r) μ)
      (b : ∀ᶠ r in l, Integrable (Y r) μ) (a' : Tendsto (fun r => ∫ ω, |X r ω| ∂μ) l (𝓝 0))
      (b' : Tendsto (fun r => ∫ ω, |Y r ω| ∂μ) l (𝓝 0)) :
      Tendsto (fun r => ∫ ω, |X r ω + Y r ω| ∂μ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using a'.add b') (.of_forall fun r => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards [a, b] with r a b
    rw [← integral_add a.abs b.abs]
    exact integral_mono (a.add b).abs (a.abs.add b.abs) fun ω => abs_add_le _ _
  induction i using Int.induction_on with
  | zero => simp only [h0, abs_zero, integral_zero]
            exact ⟨.of_forall fun _ => integrable_zero _ _ _, tendsto_const_nhds⟩
  | succ i ih =>
    have e (r : ℝ≥0) (ω : Ω) : E r ω i + (E r ω (i + 1) - E r ω i) = E r ω (i + 1) := by ring
    refine ⟨?_, by simpa only [e] using add ih.1 (hi i) ih.2 (ht i)⟩
    filter_upwards [ih.1, hi i] with r a b
    exact (a.add b).congr (.of_forall fun ω => e r ω)
  | pred i ih =>
    have e (r : ℝ≥0) (ω : Ω) : E r ω (-(i : ℤ)) + -(E r ω (-(i : ℤ) - 1 + 1) -
        E r ω (-(i : ℤ) - 1)) = E r ω (-(i : ℤ) - 1) := by rw [sub_add_cancel]; ring
    have b := hi (-(i : ℤ) - 1)
    have b' := ht (-(i : ℤ) - 1)
    have b'' : Tendsto (fun r => ∫ ω, |-(E r ω (-(i : ℤ) - 1 + 1) - E r ω (-(i : ℤ) - 1))| ∂μ)
        l (𝓝 0) := by simpa only [abs_neg] using b'
    have s := add ih.1 (b.mono fun r h => h.fun_neg) ih.2 b''
    refine ⟨?_, by simpa only [e] using s⟩
    filter_upwards [ih.1, b] with r a b
    exact (a.add b.neg).congr (.of_forall fun ω => e r ω)

variable {α : unitInterval} {B : ℝ → ℝ} {σ : Gaussian.Law} [IsProbabilityMeasure σ]

/-- The flat differences converge in law to the stationary profile. -/
theorem flatProfile_of (hα : 0 < (α : ℝ)) (hB : Tendsto B atTop atTop)
    (rc : RecentClocks.{u} α B) {ν : Gaussian.Law} {v₀ : ℝ}
    (af : Ages.AtFraction.{u} α fun X =>
      X.FlatLimit ν ∧ X.Invariant ν ∧ physicalLaw X ν = σ)
    (sr : StationaryRoughness.{u} α v₀ σ) : FlatProfile.{u} α σ := by
  refine ⟨sr.2.1, ?_⟩
  intro S _ P _ N M hm H hH J
  obtain ⟨C, r₀, hC, hr₀, rc⟩ := rc
  let X : Ages.Diagram S := ⟨α, hα, P, inferInstance, N, M, hm⟩
  obtain ⟨fl, inv, e⟩ := af S X rfl
  have cmp := ((rc S X rfl).2 ν fl inv).2
  rw [e] at cmp
  -- the evolved stationary profile and the flat differences, on one product space
  let Y : ℝ≥0 → S × Profile ℝ → Profile ℝ := fun r p =>
    Ages.repin (fun j => height (N p.1) (M p.1) r j p.2)
  let F : ℝ≥0 → S → Profile ℝ := fun r ω i =>
    Gaussian.Transfer.flat X r ω i - Gaussian.Transfer.flat X r ω 0
  have hY (r : ℝ≥0) : HasLaw (Y r) σ (P.prod σ) := (sr.2.2.2.2.2.2 S P N M hm r).1
  have mF (r : ℝ≥0) : AEMeasurable (F r) P := by
    have h := Gaussian.Transfer.flat_measurable X r
    have g (i : ℤ) : AEMeasurable (fun ω => Gaussian.Transfer.flat X r ω i) P :=
      (measurable_pi_apply i).comp_aemeasurable h
    exact AEMeasurable.of_eval fun i => (g i).sub (g 0)
  have hz : Tendsto (fun r : ℝ≥0 => C / B r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hB.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  have step (r : ℝ≥0) (p : S × Profile ℝ) (i : ℤ) :
      (F r p.1 (i + 1) - Y r p (i + 1)) - (F r p.1 i - Y r p i) =
        -((Y r p (i + 1) - Y r p i) -
          bond (scores (N p.1) (marks (M p.1))) (initialWindow r) 0 i) := by
    have := Gaussian.Transfer.flat_bond X r p.1 i
    change bond (scores (N p.1) (marks (M p.1))) (initialWindow r) 0 i = _ at this
    rw [this]
    simp only [F]
    ring
  have sites := sites_of_steps (μ := P.prod σ) (l := atTop)
    (E := fun r p i => F r p.1 i - Y r p i)
    (fun r p => by simp only [F, Y, Ages.repin, sub_self])
    (fun i => by
      filter_upwards [eventually_ge_atTop r₀.toNNReal] with r hr
      obtain ⟨a, b, -⟩ := (cmp r (Real.toNNReal_le_iff_le_coe.1 hr)).2 i
      simp only [step]
      exact (a.sub b).neg)
    (fun i => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
        (.of_forall fun r => integral_nonneg fun _ => abs_nonneg _) ?_
      filter_upwards [eventually_ge_atTop r₀.toNNReal] with r hr
      simp only [step, abs_neg]
      exact ((cmp r (Real.toNNReal_le_iff_le_coe.1 hr)).2 i).2.2)
  let ρ : Profile ℝ → J → ℝ := fun Z i => Z i
  have mρ : Measurable ρ := Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  have aY (r : ℝ≥0) : AEMeasurable (fun p => ρ (Y r p)) (P.prod σ) :=
    mρ.comp_aemeasurable (hY r).aemeasurable
  have aF (r : ℝ≥0) : AEMeasurable (fun p : S × Profile ℝ => ρ (F r p.1)) (P.prod σ) :=
    (mρ.comp_aemeasurable (mF r)).comp_fst
  have base : TendstoInDistribution (fun r p => ρ (Y r p)) atTop ρ (fun _ => P.prod σ) σ := by
    have id' (r : ℝ≥0) : IdentDistrib (fun p => ρ (Y r p)) ρ (P.prod σ) σ :=
      ⟨aY r, mρ.aemeasurable, by
        rw [← (hY r).map_eq, AEMeasurable.map_map_of_aemeasurable
          (by rw [(hY r).map_eq]; exact mρ.aemeasurable) (hY r).aemeasurable, (hY r).map_eq]
        rfl⟩
    exact tendstoInDistribution_of_identDistrib 0 (fun r => (id' 0).trans (id' r).symm) (id' 0)
  have main := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun r (p : S × Profile ℝ) => ρ (F r p.1)) ρ base
    (tendstoInMeasure_of_coordinates
      (F := (fun r (p : S × Profile ℝ) => ρ (F r p.1)) - fun r p => ρ (Y r p))
      (fun r => ((aF r).sub (aY r)).aestronglyMeasurable)
      (fun j => (sites j).1) (fun j => (sites j).2)) aF
  -- back to the clock space
  refine tendsto_law_congr main fun r => ?_
  have hflat : (fun ω (i : J) => (H ω i r : ℝ) - (H ω 0 r : ℝ)) =ᵐ[P] fun ω => ρ (F r ω) := by
    filter_upwards [flat_score hm hH] with ω hω
    funext i
    rw [hω, hω]
    rfl
  have a := mρ.comp_aemeasurable (mF r)
  refine ⟨aF r, a.congr hflat.symm, ?_⟩
  rw [Measure.map_congr hflat]
  have hf : (P.prod σ).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  calc (P.prod σ).map (fun p : S × Profile ℝ => ρ (F r p.1))
      = ((P.prod σ).map Prod.fst).map (fun ω => ρ (F r ω)) :=
        (AEMeasurable.map_map_of_aemeasurable (by rw [hf]; exact a)
          measurable_fst.aemeasurable).symm
    _ = _ := by rw [hf]

/-- The law of the profile is determined by the fraction. -/
theorem flatProfile_unique {μ : Gaussian.Law} [IsProbabilityMeasure μ]
    (h : FlatProfile.{u} α σ) (k : FlatProfile.{u} α μ) : σ = μ := by
  obtain ⟨⟨S, _, P, _, N, B, hm⟩, ex⟩ := flat_exists.{u} α
  obtain ⟨H, hH⟩ := ex S P N B hm
  refine IsProjectiveLimit.unique (P := fun J : Finset ℤ => μ.map J.restrict) (fun J => ?_)
    fun J => rfl
  exact tendstoInDistribution_unique _ (h.2 S P N B hm H hH J) (k.2 S P N B hm H hH J)

omit [IsProbabilityMeasure σ] in
/-- The rate at every length gives the limit. -/
theorem stepVarianceOf_of {D : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ᵐ Y ∂σ, Y 0 = 0)
    (h : Gaussian.StepVariance σ δ D) : StepVarianceOf σ D := by
  obtain ⟨-, C, hC, h⟩ := h
  constructor
  · intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · refine (integrable_zero _ _ σ).congr (h0.mono fun Y hY => ?_)
      simp [hY]
    · exact (h l hl).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun l : ℕ => C * (l : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun l hl => (h l hl).2) z

/-- D is determined by the fraction. -/
theorem stepVarianceAt_unique {D D' : ℝ≥0} (h : FlatProfile.{u} α σ) (k : StepVarianceOf σ D)
    (k' : StepVarianceAt.{u} α D') : D' = D := by
  obtain ⟨μ, _, h', k'⟩ := k'
  obtain rfl := flatProfile_unique h h'
  exact NNReal.coe_injective (tendsto_nhds_unique k'.2 k.2)

omit [IsProbabilityMeasure σ] in
/-- The two clauses of the book on the profile, from the roughness of the library. -/
theorem profile_clauses {v₀ : ℝ} (sr : StationaryRoughness.{u} α v₀ σ) :
    ZeroMeanSteps σ ∧ GrowthStationary.{u} α σ := by
  refine ⟨fun i => ?_, fun S _ P _ N B hm t => (sr.2.2.2.2.2.2 S P N B hm t).1⟩
  obtain ⟨a, a'⟩ := sr.2.2.2.1 (i + 1)
  obtain ⟨b, b'⟩ := sr.2.2.2.1 i
  exact ⟨a.sub b, by rw [integral_sub a b, a', b', sub_zero]⟩

end TetrominoDeposition.Goe
