/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). A limit in law of the averaged laws is
invariant under independent clocks. The flow is a finite maximum of inputs, so its mean after
a time is a continuous function of the start. A fixed step along the grid moves only the ends
of the mean. Dyadic times approach every time from the right. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Sh.Equilibrium.Averaged

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed Ages

universe u

/-- At fixed clocks the flow is a finite maximum of the starting heights plus constants. -/
lemma flow_continuous (hp : PathMaxima) {n : Counts} (hn : good n) (t : Time) :
    Continuous fun p : Profile ℝ => flowOf n p t := by
  refine continuous_pi fun y => ?_
  obtain ⟨hfin, h0, hv, hmax⟩ := ((hp 1 (by simp)).2 n hn full).2 0 t zero_le y
  let F := hfin.toFinset
  have hF {x : ℤ} : x ∈ F ↔ best 1 n full 0 t x y ≠ ⊥ := by simp [F]
  have hne : F.Nonempty := ⟨y, hF.2 fun h => by rw [h] at h0; exact absurd h0 (by simp)⟩
  let b : ℤ → ℝ := fun x => (best 1 n full 0 t x y).unbotD 0
  have hb {x : ℤ} (hx : x ∈ F) : IsGreatest (valuesAt 1 n full 0 t x y) (b x) :=
    ((hv x).2.1 _).1 (by
      obtain ⟨v, h⟩ := WithBot.ne_bot_iff_exists.1 (hF.1 hx)
      simp only [b, ← h, WithBot.unbotD_coe])
  have e : (fun p : Profile ℝ => flowOf n p t y) = fun p => F.sup' hne fun x => p x + b x := by
    funext p
    refine le_antisymm ?_ (Finset.sup'_le hne _ fun x hx => ?_)
    · obtain ⟨x, v, cs, hm, hx⟩ := (hmax p).1
      have hxF : x ∈ F := hF.2 fun h =>
        notMem_empty v ((hv x).1.1 h ▸ (⟨cs, hm⟩ : v ∈ valuesAt 1 n full 0 t x y))
      have h1 := (hb hxF).2 ⟨cs, hm⟩
      change run 1 n full 0 p t y ≤ _
      rw [hx]
      exact (add_le_add le_rfl h1).trans (Finset.le_sup' (fun x => p x + b x) hxF)
    · obtain ⟨cs, hc⟩ := (hb hx).1
      exact (hmax p).2 ⟨x, b x, cs, hc, rfl⟩
  rw [e]
  exact Continuous.finset_sup'_apply hne fun x _ => (continuous_apply x).add continuous_const

/-- The profile after a further time t, pinned again. -/
def after (t : Time) (z : Profile ℝ × Counts) : Profile ℝ := repin (flowOf z.2 z.1 t)

lemma after_measurable (hp : PathMaxima) (t : Time) : Measurable (after t) :=
  repin_continuous.measurable.comp (Measurable.of_eval fun y => flowAt_measurable hp t y)

lemma after_repin (hp : PathMaxima) {n : Counts} (hn : good n) (t : Time) (p : Profile ℝ) :
    after t (repin p, n) = after t (p, n) := by
  have h : flowOf n (repin p) t = fun y => flowOf n p t y + -(p 0) :=
    flow_add_const hp hn p (-(p 0)) t
  funext y
  simp only [after, h, repin]
  ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {G : Profile ℝ → ℝ} {M : ℝ}

/-- The mean of G after a further time t, as a function of the start. -/
def meanAfter (P : Measure Ω) (N : Ω → Counts) (t : Time) (G : Profile ℝ → ℝ) (p : Profile ℝ) :
    ℝ := ∫ ω, G (after t (p, N ω)) ∂P

lemma test_integrable {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} [IsFiniteMeasure κ]
    {f : Z → Profile ℝ} (hf : Measurable f) (hG : Continuous G) (hM : ∀ p, |G p| ≤ M) :
    Integrable (fun z => G (f z)) κ :=
  Integrable.of_bound (hG.measurable.comp hf).aestronglyMeasurable M
    (Eventually.of_forall fun _ => hM _)

lemma meanAfter_bound (t : Time) (hM : ∀ p, |G p| ≤ M) (p : Profile ℝ) :
    |meanAfter P N t G p| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => G (after t (p, N ω)))
    (C := M) (Eventually.of_forall fun _ => hM _)
  simpa [meanAfter] using h

lemma meanAfter_continuous (hp : PathMaxima) (hc : Clocks P N) (t : Time) (hG : Continuous G)
    (hM : ∀ p, |G p| ≤ M) : Continuous (meanAfter P N t G) := by
  refine continuous_of_dominated (bound := fun _ => M) (fun p => ?_)
    (fun p => Eventually.of_forall fun ω => hM _) (integrable_const M) ?_
  · exact (hG.measurable.comp ((after_measurable hp t).comp
      (measurable_const.prodMk hc.1))).aestronglyMeasurable
  · filter_upwards [search_event hc] with ω hω
    exact hG.comp (repin_continuous.comp (flow_continuous hp hω.1 t))

/-- A further time t moves the law at age s to the law at age s + t. -/
lemma ageLaw_after (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) (s t : Time) (hG : Continuous G)
    (hM : ∀ p, |G p| ≤ M) :
    ∫ p, meanAfter P N t G p ∂(ageLaw hp hc e s : Measure (Profile ℝ)) =
      ∫ p, G p ∂(ageLaw hp hc e (s + t) : Measure (Profile ℝ)) := by
  have m1 (r : Time) : Measurable fun ω => agePin e r (N ω) := (agePin_measurable hp e r).comp hc.1
  have hcut := (cut_law hp hc (line e) s).comp (hG.measurable.comp (after_measurable hp t))
  have mz : Measurable fun z : Ω × Ω => after t (flowOf (N z.1) (line e) s, N z.2) :=
    (after_measurable hp t).comp (((flow_measurable hp hc _ s).comp measurable_fst).prodMk
      (hc.1.comp measurable_snd))
  change ∫ p, meanAfter P N t G p ∂P.map (fun ω => agePin e s (N ω)) =
    ∫ p, G p ∂P.map (fun ω => agePin e (s + t) (N ω))
  rw [integral_map (m1 s).aemeasurable
      (meanAfter_continuous hp hc t hG hM).aestronglyMeasurable,
    integral_map (m1 (s + t)).aemeasurable hG.aestronglyMeasurable]
  calc ∫ ω, meanAfter P N t G (agePin e s (N ω)) ∂P
      = ∫ ω, ∫ ω', G (after t (flowOf (N ω) (line e) s, N ω')) ∂P ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => integral_congr_ae ?_)
        filter_upwards [search_event hc] with ω' hω'
        exact congrArg G (after_repin hp hω'.1 t _)
    _ = ∫ z : Ω × Ω, G (after t (flowOf (N z.1) (line e) s, N z.2)) ∂P.prod P :=
        (integral_prod _ (test_integrable mz hG hM)).symm
    _ = ∫ ω, G (after t (flowOf (N ω) (line e) s, later s (N ω))) ∂P := hcut.integral_eq.symm
    _ = ∫ ω, G (agePin e (s + t) (N ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [search_event hc] with ω hω
        simp only [after, agePin, flow_cut hp hω.1]

/-- A shift by j of a bounded sequence changes its sum by at most the two ends. -/
lemma shift_sum {a : ℕ → ℝ} (ha : ∀ k, |a k| ≤ M) (n j : ℕ) :
    |∑ k ∈ Finset.range n, a (k + j) - ∑ k ∈ Finset.range n, a k| ≤ j * (2 * M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : ∑ k ∈ Finset.range n, a (k + (j + 1)) - ∑ k ∈ Finset.range n, a (k + j) =
        a (n + j) - a j := by
      rw [← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub (fun k => a (k + j)) n
      simp only [zero_add] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by rw [show k + (j + 1) = k + 1 + j by ring]
    have h1 := abs_le.1 (ha (n + j))
    have h2 := abs_le.1 (ha j)
    have h3 := abs_le.1 ih
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩

lemma mean_integral {X : Type*} [MeasurableSpace X] (μ : ℕ → ProbabilityMeasure X) (K : ℕ)
    {f : X → ℝ} (hf : ∀ k, Integrable f (μ k : Measure X)) :
    ∫ x, f x ∂(meanLaw μ K : Measure X) =
      ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫ x, f x ∂(μ k : Measure X) := by
  change ∫ x, f x ∂(((K + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (K + 1), (μ k : Measure X)) = _
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ => hf k, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- On the grid of mesh 2^-(a+m), a step of j/2^a changes the mean of G by at most j 2M/2^m. -/
lemma grid_step (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) (hG : Continuous G)
    (hM : ∀ p, |G p| ≤ M) (j a m : ℕ) (ham : a ≤ m) :
    |∫ p, meanAfter P N (j / 2 ^ a) G p ∂(gridLaw hp hc e m : Measure (Profile ℝ)) -
      ∫ p, G p ∂(gridLaw hp hc e m : Measure (Profile ℝ))| ≤ j * (2 * M) * (1 / 2 ^ m) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hQ := meanAfter_continuous hp hc (j / 2 ^ a) hG hM
  let b : ℕ → ℝ := fun k => ∫ p, G p ∂(ageLaw hp hc e (k / 2 ^ m) : Measure (Profile ℝ))
  have hb (k : ℕ) : |b k| ≤ M := by
    have h := norm_integral_le_of_norm_le_const
      (μ := (ageLaw hp hc e (k / 2 ^ m) : Measure (Profile ℝ))) (f := G)
      (C := M) (Eventually.of_forall fun p => hM p)
    simpa [b] using h
  have h1 (k : ℕ) : ∫ p, meanAfter P N (j / 2 ^ a) G p
      ∂(ageLaw hp hc e (k / 2 ^ m) : Measure (Profile ℝ)) = b (k + j * 2 ^ (m - a)) := by
    rw [ageLaw_after hp hc e _ _ hG hM]
    have : (k / 2 ^ m + j / 2 ^ a : Time) = ((k + j * 2 ^ (m - a) : ℕ) : Time) / 2 ^ m := by
      have h2 : (2 : Time) ^ m = 2 ^ a * 2 ^ (m - a) := by rw [← pow_add, Nat.add_sub_cancel' ham]
      push_cast
      rw [h2]
      field_simp
    rw [this]
  have i1 (k : ℕ) : Integrable (meanAfter P N (j / 2 ^ a) G)
      (ageLaw hp hc e (k / 2 ^ m) : Measure (Profile ℝ)) :=
    test_integrable measurable_id hQ (meanAfter_bound _ hM)
  have i2 (k : ℕ) : Integrable G (ageLaw hp hc e (k / 2 ^ m) : Measure (Profile ℝ)) :=
    test_integrable measurable_id hG hM
  unfold gridLaw
  rw [mean_integral _ _ i1, mean_integral _ _ i2, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]
  simp only [h1]
  have h3 := shift_sum hb (4 ^ m + 1) (j * 2 ^ (m - a))
  have h4 : ((2:ℝ) ^ (m - a)) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  have h5 : (((4 ^ m : ℕ) : ℝ) + 1)⁻¹ ≤ 1 / (2 ^ m * 2 ^ m) := by
    rw [← mul_pow, one_div]
    refine inv_anti₀ (by positivity) ?_
    push_cast
    norm_num
  calc _ ≤ 1 / (2 ^ m * 2 ^ m) * ((j * 2 ^ (m - a) : ℕ) * (2 * M)) :=
        mul_le_mul h5 h3 (abs_nonneg _) (by positivity)
    _ ≤ 1 / (2 ^ m * 2 ^ m) * ((j * 2 ^ m) * (2 * M)) := by
        push_cast
        gcongr
    _ = _ := by field_simp

/-- The limit keeps the mean of a test after a dyadic time. -/
lemma limit_dyadic (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ProbabilityMeasure (Profile ℝ)} (h : Tendsto (gridLaw hp hc e ∘ φ) atTop (𝓝 ν))
    (hG : Continuous G) (hM : ∀ p, |G p| ≤ M) (j a : ℕ) :
    ∫ p, meanAfter P N (j / 2 ^ a) G p ∂(ν : Measure (Profile ℝ)) =
      ∫ p, G p ∂(ν : Measure (Profile ℝ)) := by
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
  have h1 := hi (bddOf G hG M hM)
  have h2 := hi (bddOf _ (meanAfter_continuous hp hc (j / 2 ^ a) hG hM) M (meanAfter_bound _ hM))
  have h3 := h2.sub h1
  have h4 : Tendsto (fun k => j * (2 * M) * (1 / (2:ℝ) ^ φ k)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).comp
      hφ.tendsto_atTop).inv_tendsto_atTop.const_mul (j * (2 * M))
    simpa [Function.comp_def, one_div] using this
  have h5 := squeeze_zero_norm' (f := fun k =>
      ∫ p, meanAfter P N (j / 2 ^ a) G p ∂(gridLaw hp hc e (φ k) : Measure (Profile ℝ)) -
        ∫ p, G p ∂(gridLaw hp hc e (φ k) : Measure (Profile ℝ))) (by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop a] with k hk
    exact grid_step hp hc e hG hM j a (φ k) hk) h4
  exact sub_eq_zero.1 (tendsto_nhds_unique h3 h5)

/-- Dyadic times at or right of t. -/
def upper (t : Time) (n : ℕ) : Time := (⌈t * 2 ^ n⌉₊ : Time) / 2 ^ n

lemma upper_tendsto (t : Time) : Tendsto (upper t) atTop (𝓝[≥] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h1 : Tendsto (fun n : ℕ => t + 1 / (2 : Time) ^ n) atTop (𝓝 t) := by
      have h : Tendsto (fun n : ℕ => ((1 / 2 : Time)) ^ n) atTop (𝓝 0) :=
        NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
          rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
      simpa [one_div, inv_pow] using h.const_add t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => ?_) fun n => ?_
    · exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)
    · change (⌈t * 2 ^ n⌉₊ : Time) / 2 ^ n ≤ t + 1 / 2 ^ n
      rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity)).le
  · exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)

lemma after_right {n : Counts} (hn : good n) (p : Profile ℝ) (t : Time) :
    Tendsto (fun k => after (upper t k) (p, n)) atTop (𝓝 (after t (p, n))) := by
  refine (repin_continuous.tendsto _).comp (tendsto_pi_nhds.2 fun y => ?_)
  have h := (flow_cadlag reads_one hn (marks full) 0 p y).1 t
  have h' : ContinuousWithinAt (fun r => flowOf n p r y) (Ici t) t :=
    continuousWithinAt_Ioi_iff_Ici.1 h
  exact h'.tendsto.comp (upper_tendsto t)

/-- The limit keeps the mean of a test after every time. -/
lemma limit_test (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ProbabilityMeasure (Profile ℝ)} (h : Tendsto (gridLaw hp hc e ∘ φ) atTop (𝓝 ν))
    (hG : Continuous G) (hM : ∀ p, |G p| ≤ M) (t : Time) :
    ∫ p, meanAfter P N t G p ∂(ν : Measure (Profile ℝ)) =
      ∫ p, G p ∂(ν : Measure (Profile ℝ)) := by
  have h1 (p : Profile ℝ) : Tendsto (fun k => meanAfter P N (upper t k) G p) atTop
      (𝓝 (meanAfter P N t G p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k => ?_)
      (integrable_const M) (fun k => Eventually.of_forall fun ω => hM _) ?_
    · exact (hG.measurable.comp ((after_measurable hp _).comp
        (measurable_const.prodMk hc.1))).aestronglyMeasurable
    · filter_upwards [search_event hc] with ω hω
      exact (hG.tendsto _).comp (after_right hω.1 p t)
  have h2 := tendsto_integral_of_dominated_convergence (μ := (ν : Measure (Profile ℝ)))
    (fun _ => M) (fun k => (meanAfter_continuous hp hc (upper t k) hG hM).aestronglyMeasurable)
    (integrable_const M) (fun k => Eventually.of_forall fun p => meanAfter_bound _ hM p)
    (Eventually.of_forall h1)
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun k => ?_)
  exact (limit_dyadic hp hc e hφ h hG hM _ _).symm

/-- **Invariance.** The limit is kept by any independent clocks, on any space. -/
theorem limit_invariant (hp : PathMaxima) (hc : Clocks P N) (e : ℝ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {ν : ProbabilityMeasure (Profile ℝ)}
    (h : Tendsto (gridLaw hp hc e ∘ φ) atTop (𝓝 ν)) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {N' : Ω' → Counts} (hc' : Clocks P' N')
    (t : Time) :
    HasLaw (fun z : Profile ℝ × Ω' => repin (run 1 (N' z.2) full 0 z.1 t))
      (ν : Measure (Profile ℝ)) ((ν : Measure (Profile ℝ)).prod P') := by
  have mΦ : Measurable fun z : Profile ℝ × Ω' => after t (z.1, N' z.2) :=
    (after_measurable hp t).comp (measurable_fst.prodMk (hc'.1.comp measurable_snd))
  change HasLaw (fun z : Profile ℝ × Ω' => after t (z.1, N' z.2)) _ _
  refine ⟨mΦ.aemeasurable, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff
    (μ := (ν : Measure (Profile ℝ)).prod P') mΦ.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hM (p : Profile ℝ) : |g p| ≤ ‖g‖ := g.norm_coe_le_norm p
  rw [integral_map mΦ.aemeasurable g.continuous.aestronglyMeasurable,
    integral_prod _ (test_integrable mΦ g.continuous hM)]
  refine Eq.trans ?_ (limit_test hp hc e hφ h g.continuous hM t)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have k := ((input_law (Anchor.full_marked hc') (Anchor.full_marked hc)).comp measurable_fst).comp
    (g.continuous.measurable.comp ((after_measurable hp t).comp
      (measurable_const (a := p) |>.prodMk measurable_id)))
  exact k.integral_eq

end TetrominoDeposition.Sh.Equilibrium
