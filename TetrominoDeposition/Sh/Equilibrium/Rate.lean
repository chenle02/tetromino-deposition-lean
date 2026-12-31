/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The mean gain of a kept law in unit time is
the mean of the speed at its random slope. Over a long time the line of the random slope
replaces the profile, and from a line the mean height over time tends to the speed. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Gain

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed Ages

universe u

/-- The clauses of `AnchorSpeedShape` for one function g. -/
def SpeedIs (g : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
      anchorSpeed P N = g ∧
      (∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P) ∧
      (∀ (t : Time) (u : ℝ), anchorMean P N t u ≤ t * g u) ∧
      (∀ u : ℝ, Tendsto (fun t : Time => anchorMean P N t u / t) atTop (𝓝 (g u))) ∧
      (∀ u : ℝ, g (-u) = g u) ∧ ConvexOn ℝ Set.univ g ∧ (∀ u w : ℝ, |g u - g w| ≤ |u - w|) ∧
      ∀ u : ℝ, 1 + |u| ≤ g u

lemma speed_exists (h : AnchorSpeedShape.{u}) : ∃ g, SpeedIs.{u} g := h

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : ProbabilityMeasure (Profile ℝ)} {B : ℝ≥0}

lemma mean_nonneg (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N) (t : Time) (e : ℝ) :
    0 ≤ anchorMean P N t e := by
  rw [← height_mean hs hc]
  refine integral_nonneg_of_ae ?_
  filter_upwards [search_event hc] with ω hω
  have h := flow_ge hp hω.1 (line e) t 0
  simpa [line] using h

lemma speed_continuous {g : ℝ → ℝ} (lip : ∀ u w : ℝ, |g u - g w| ≤ |u - w|) : Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using lip x y

/-- Over k units of time the line of the random slope gives the mean gain up to δk. -/
lemma rate_near (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N) (h : ν ∈ Moderate B)
    (inv : ∀ t : Time, HasLaw (fun z : Profile ℝ × Ω => after t (z.1, N z.2))
      (ν : Measure (Profile ℝ)) ((ν : Measure (Profile ℝ)).prod P))
    {A : Profile ℝ → ℝ} (hAm : Measurable A)
    (hi : ∀ m, Integrable (fun p => spread (A p) m p) (ν : Measure (Profile ℝ)))
    (hl : Tendsto (fun m : ℕ => (∫ p, spread (A p) m p ∂(ν : Measure (Profile ℝ))) / m)
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      Integrable (fun p => anchorMean P N k (A p)) (ν : Measure (Profile ℝ)) ∧
      |k * meanRise P N ν 1 0 - ∫ p, anchorMean P N k (A p) ∂(ν : Measure (Profile ℝ))|
        ≤ δ * k := by
  filter_upwards [replace_small hp hc hi hl hδ] with k hk
  let κ := (ν : Measure (Profile ℝ)).prod P
  let S : Profile ℝ × Ω → ℝ := fun z => flowOf (N z.2) z.1 k 0
  let L : Profile ℝ × Ω → ℝ := fun z => flowOf (N z.2) (line (A z.1)) k 0
  have pin : ∀ᵐ z ∂κ, z.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae h.1
  have mN : Measurable fun z : Profile ℝ × Ω => N z.2 := hc.1.comp measurable_snd
  have mS : Measurable S := (flowAt_measurable hp k 0).comp (measurable_fst.prodMk mN)
  have ml : Measurable fun z : Profile ℝ × Ω => line (A z.1) :=
    Measurable.of_eval fun x => (hAm.comp measurable_fst).mul_const _
  have mL : Measurable L := (flowAt_measurable hp k 0).comp (ml.prodMk mN)
  have eS : (fun z : Profile ℝ × Ω => flowOf (N z.2) z.1 k 0 - z.1 0) =ᵐ[κ] S :=
    pin.mono fun z hz => by simp only [S, hz, sub_zero]
  have iS : Integrable S κ := (rise_integrable hp hc h k 0).congr eS
  have iD : Integrable (fun z => S z - L z) κ := by
    refine ⟨(mS.sub mL).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hk.trans_lt ENNReal.ofReal_lt_top
  have iL : Integrable L κ := (iS.sub iD).congr (Eventually.of_forall fun z => by
    simp only [Pi.sub_apply]; ring)
  have inner (p : Profile ℝ) : ∫ ω, L (p, ω) ∂P = anchorMean P N k (A p) :=
    height_mean hs hc (A p) k
  have mean : ∫ z, L z ∂κ = ∫ p, anchorMean P N k (A p) ∂(ν : Measure (Profile ℝ)) :=
    (integral_prod _ iL).trans (integral_congr_ae (Eventually.of_forall inner))
  refine ⟨iL.integral_prod_left.congr (Eventually.of_forall inner), ?_⟩
  have r := rise_linear hp hc h inv k 0
  rw [NNReal.coe_natCast] at r
  rw [← r, ← mean, show meanRise P N ν k 0 = ∫ z, S z ∂κ from integral_congr_ae eS,
    ← integral_sub iS iL]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => abs_nonneg _)
    iD.abs.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hk

/-- **The rate of a kept law** is the mean of the speed at its random slope. -/
theorem rate_mean (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N) (h : ν ∈ Moderate B)
    (inv : ∀ t : Time, HasLaw (fun z : Profile ℝ × Ω => after t (z.1, N z.2))
      (ν : Measure (Profile ℝ)) ((ν : Measure (Profile ℝ)).prod P))
    {g : ℝ → ℝ} (hg : SpeedIs.{u} g) {A : Profile ℝ → ℝ} (hAm : Measurable A)
    (hA : Integrable A (ν : Measure (Profile ℝ)))
    (hi : ∀ m, Integrable (fun p => spread (A p) m p) (ν : Measure (Profile ℝ)))
    (hl : Tendsto (fun m : ℕ => (∫ p, spread (A p) m p ∂(ν : Measure (Profile ℝ))) / m)
      atTop (𝓝 0)) :
    Integrable (fun p => g (A p)) (ν : Measure (Profile ℝ)) ∧
      meanRise P N ν 1 0 = ∫ p, g (A p) ∂(ν : Measure (Profile ℝ)) := by
  obtain ⟨-, -, up, lim, -, -, lip, low⟩ := hg Ω P N hc
  have g0 (u : ℝ) : 0 ≤ g u := by linarith [low u, abs_nonneg u]
  have gb (u : ℝ) : g u ≤ g 0 + |u| := by
    have := (le_abs_self _).trans (lip u 0)
    rw [sub_zero] at this
    linarith
  have iB : Integrable (fun p => g 0 + |A p|) (ν : Measure (Profile ℝ)) :=
    (integrable_const _).add hA.abs
  refine ⟨iB.mono' ((speed_continuous lip).measurable.comp hAm).aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (g0 _)]; exact gb _), ?_⟩
  have near {δ : ℝ} (hδ : 0 < δ) := rate_near hp hs hc h inv hAm hi hl hδ
  have conv : Tendsto (fun k : ℕ => ∫ p, anchorMean P N k (A p) / k ∂(ν : Measure (Profile ℝ)))
      atTop (𝓝 (∫ p, g (A p) ∂(ν : Measure (Profile ℝ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => g 0 + |A p|) ?_ ?_ iB ?_
    · exact (near one_pos).mono fun k hk => (hk.1.div_const _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0:ℝ) < k := Nat.cast_pos.2 hk
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mean_nonneg hp hs hc _ _) hk'.le),
        div_le_iff₀ hk']
      have a := up k (A p)
      rw [NNReal.coe_natCast] at a
      nlinarith [gb (A p)]
    · refine Eventually.of_forall fun p => ?_
      have a := (lim (A p)).comp (tendsto_natCast_atTop_atTop (R := Time))
      simpa only [Function.comp_def, NNReal.coe_natCast] using a
  refine eq_of_abs_sub_le_all fun δ hδ => ?_
  refine le_of_tendsto (tendsto_const_nhds.sub conv).abs ?_
  filter_upwards [near hδ, eventually_gt_atTop 0] with k hk k0
  have hk' : (0:ℝ) < k := Nat.cast_pos.2 k0
  rw [integral_div]
  refine le_of_mul_le_mul_right ?_ hk'
  calc _ = |k * meanRise P N ν 1 0 - ∫ p, anchorMean P N k (A p) ∂(ν : Measure (Profile ℝ))| := by
        rw [← abs_of_pos hk', ← abs_mul, abs_of_pos hk']
        congr 1
        field_simp
    _ ≤ _ := hk.2

/-- The mean gain is the same at every site. -/
theorem rise_site (hp : PathMaxima) (hc : Clocks P N) (h : ν ∈ Moderate B)
    (inv : ∀ t : Time, HasLaw (fun z : Profile ℝ × Ω => after t (z.1, N z.2))
      (ν : Measure (Profile ℝ)) ((ν : Measure (Profile ℝ)).prod P)) (t : Time) (i : ℤ) :
    meanRise P N ν t i = meanRise P N ν t 0 := by
  let κ := (ν : Measure (Profile ℝ)).prod P
  have ip := moderate_height h i
  have e1 : ∫ z : Profile ℝ × Ω, after t (z.1, N z.2) i ∂κ = ∫ p, p i ∂(ν : Measure (Profile ℝ)) :=
    (inv t).integral_comp (f := fun p : Profile ℝ => p i)
      (measurable_pi_apply i).aestronglyMeasurable
  have i1 : Integrable (fun z : Profile ℝ × Ω => z.1 i) κ := ip.comp_fst P
  have i2 : Integrable (fun z : Profile ℝ × Ω => after t (z.1, N z.2) i) κ := by
    have k := ip
    rw [← (inv t).map_eq] at k
    exact (integrable_map_measure k.1 (inv t).aemeasurable).1 k
  have e2 : ∫ z : Profile ℝ × Ω, z.1 i ∂κ = ∫ p, p i ∂(ν : Measure (Profile ℝ)) := by
    rw [integral_fun_fst (fun p : Profile ℝ => p i)]; simp
  have key : meanRise P N ν t i - meanRise P N ν t 0 =
      ∫ z : Profile ℝ × Ω, (after t (z.1, N z.2) i - z.1 i) ∂κ := by
    rw [meanRise, meanRise, ← integral_sub (rise_integrable hp hc h t i)
      (rise_integrable hp hc h t 0)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.1] with z hz
    simp only [after, repin, hz]
    ring
  rw [integral_sub i2 i1, e1, e2, sub_self] at key
  exact sub_eq_zero.1 key

end TetrominoDeposition.Sh.Equilibrium
