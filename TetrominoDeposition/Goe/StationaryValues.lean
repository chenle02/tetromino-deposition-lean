/-
Le Chen. For L:goe-stationary: the values of the rescaled profile at finitely many points
converge in law to those of Brownian motion. The expected maxima at the sites are compared
with the Gaussian walk by the conclusion of `Gaussian.ConditionalReplacement`, and the walk is
read from the limiting path itself. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.StationaryProfile
public import TetrominoDeposition.Goe.StationaryMotion
public import TetrominoDeposition.Goe.StationaryMaxima
import TetrominoDeposition.Gaussian.WalkBounds
import TetrominoDeposition.Cell.SpatialOscillationSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe.Scaling

open Graphical Gaussian

section Maxima

variable {ι : Type*} [Fintype ι]

lemma over_near (b v w : ι → ℝ) : |maxOver b v - maxOver b w| ≤ ∑ j, |v j - w j| := by
  have one (v w : ι → ℝ) : maxOver b v ≤ maxOver b w + ∑ j, |v j - w j| :=
    over_le (add_nonneg (over_nonneg _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) fun j => by
      have h1 := le_over b w j
      have h2 : |v j - w j| ≤ ∑ j, |v j - w j| :=
        Finset.single_le_sum (f := fun j => |v j - w j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h3 := le_abs_self (v j - w j)
      linarith
  have h1 := one v w
  have h2 := one w v
  simp only [abs_sub_comm (w _)] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma over_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (b : ι → ℝ) {v : Ω → ι → ℝ} (h : ∀ j, Integrable (fun ω => v ω j) μ) :
    Integrable (fun ω => maxOver b (v ω)) μ := by
  have m : AEStronglyMeasurable (fun ω => maxOver b (v ω)) μ :=
    ((over_continuous b).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j => (h j).aemeasurable)).aestronglyMeasurable
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ =>
    ((h j).sub (integrable_const (b j))).abs) m (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (over_nonneg _ _)]
  refine over_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun j => (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f := fun j => |v ω j - b j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

/-- The maximum over the sites i j of a pinned profile is an offered maximum. Sites may
coincide, and may be zero. -/
lemma over_offered (i : ι → ℤ) (b : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (I : Finset ℤ) (hI : I.Nonempty) (F : ℤ → ℝ), (∀ z ∈ I, z = 0 ∨ ∃ j, z = i j) ∧
      ∀ Y : Profile ℝ, Y 0 = 0 → maxOver b (fun j => Y (i j) / r) = offered I hI F Y / r := by
  classical
  let g : Option ι → ℤ := fun o => o.elim 0 i
  let K (z : ℤ) : Finset (Option ι) := Finset.univ.filter fun o => g o = z
  let c : Option ι → ℝ := fun o => o.elim 0 fun j => -(r * b j)
  let F : ℤ → ℝ := fun z => if h : (K z).Nonempty then (K z).sup' h c else 0
  let I : Finset ℤ := Finset.univ.image g
  have hI : I.Nonempty := Finset.univ_nonempty.image _
  have up (o : Option ι) : c o ≤ F (g o) := by
    have m : o ∈ K (g o) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have ne : (K (g o)).Nonempty := ⟨o, m⟩
    simp only [F, dite_eq_left ne]
    exact Finset.le_sup' c m
  have hit (z : ℤ) (hz : z ∈ I) : ∃ o, g o = z ∧ F z = c o := by
    obtain ⟨o, _, ho⟩ := Finset.mem_image.1 hz
    have ne : (K z).Nonempty := ⟨o, Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩⟩
    obtain ⟨p, hp, e⟩ := Finset.exists_mem_eq_sup' ne c
    exact ⟨p, (Finset.mem_filter.1 hp).2, by simp only [F, dite_eq_left ne, e]⟩
  refine ⟨I, hI, F, fun z hz => ?_, fun Y hY => ?_⟩
  · obtain ⟨o, ho, _⟩ := hit z hz
    rcases o with _ | j
    · exact .inl ho.symm
    · exact .inr ⟨j, ho.symm⟩
  · have le (o : Option ι) : Y (g o) + c o ≤ offered I hI F Y := by
      have h1 := up o
      have h2 : Y (g o) + F (g o) ≤ offered I hI F Y :=
        Finset.le_sup' (fun z => Y z + F z) (Finset.mem_image_of_mem g (Finset.mem_univ o))
      linarith
    apply le_antisymm
    · refine over_le (div_nonneg ?_ hr.le) fun j => ?_
      · have : Y 0 + 0 ≤ offered I hI F Y := le none
        linarith
      · have : Y (i j) + -(r * b j) ≤ offered I hI F Y := le (some j)
        rw [le_div_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne']
        linarith
    · rw [div_le_iff₀ hr]
      refine Finset.sup'_le hI _ fun z hz => ?_
      obtain ⟨o, ho, e⟩ := hit z hz
      rw [e, ← ho]
      rcases o with _ | j
      · change Y 0 + 0 ≤ _
        rw [hY, add_zero]
        exact mul_nonneg (over_nonneg _ _) hr.le
      · change Y (i j) + -(r * b j) ≤ _
        have := mul_le_mul_of_nonneg_right (le_over b (fun j => Y (i j) / r) j) hr.le
        rw [sub_mul, div_mul_cancel₀ _ hr.ne'] at this
        linarith

end Maxima

/-- The conclusion of `Gaussian.ConditionalReplacement`. -/
def ReplacesWalk (σ : Law) (D : ℝ≥0) (a C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
    ∀ n : ℕ, n₀ ≤ n → ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius n →
    ∀ f : ℤ → ℝ, Integrable (offered I hI f) σ ∧ Integrable (offered I hI f) ν ∧
      |(∫ X, offered I hI f X ∂σ) - (∫ X, offered I hI f X ∂ν)| ≤
        C * Real.sqrt n * (n:ℝ) ^ (-a)

variable {σ : Law} [IsProbabilityMeasure σ] {D : ℝ≥0} {β : Measure C(ℝ, ℝ)}
  [IsProbabilityMeasure β] {J : Finset ℝ}

/-- The profile at the sites, rescaled. -/
def siteValues (J : Finset ℝ) (n : ℝ) (Y : Profile ℝ) : J → ℝ :=
  fun j => Y ⌊n ^ (2 / 3 : ℝ) * j⌋ / n ^ (1 / 3 : ℝ)

/-- The limiting path at the same sites. -/
def atGrid (J : Finset ℝ) (n : ℝ) (f : C(ℝ, ℝ)) : J → ℝ :=
  fun j => f (⌊n ^ (2 / 3 : ℝ) * j⌋ / n ^ (2 / 3 : ℝ))

lemma atGrid_walk (J : Finset ℝ) {n : ℝ} (hn : 1 ≤ n) (f : C(ℝ, ℝ)) :
    siteValues J n (gridWalk (n ^ (2 / 3 : ℝ)) f) = atGrid J n f := by
  obtain ⟨_, hr, e⟩ := scale_powers hn
  funext j
  have : √(n ^ (2 / 3 : ℝ)) = n ^ (1 / 3 : ℝ) := by rw [← e, Real.sqrt_sq (by linarith)]
  rw [siteValues, atGrid, gridWalk, this, mul_div_cancel_left₀ _ (by linarith)]

lemma atGrid_integrable (hβ : BrownianLaw D β) {n : ℝ} (hn : 1 ≤ n) (j : J) :
    Integrable (fun f => atGrid J n f j) β := by
  obtain ⟨hs, _, _⟩ := scale_powers hn
  have m := gridWalk_measurable (n ^ (2 / 3 : ℝ))
  have w := gridWalk_walk hβ (by linarith : 0 < n ^ (2 / 3 : ℝ))
  have : IsProbabilityMeasure (β.map (gridWalk (n ^ (2 / 3 : ℝ)))) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have i := ((walk_mean w ⌊n ^ (2 / 3 : ℝ) * j⌋).1.comp_measurable m).div_const (n ^ (1 / 3 : ℝ))
  exact i.congr (.of_forall fun f => congrFun (atGrid_walk J hn f) j)

omit [IsProbabilityMeasure σ] in
lemma siteValues_integrable (hp : ProfileInput σ) (n : ℝ) (j : J) :
    Integrable (fun Y => siteValues J n Y j) σ := (hp.2.1 _).1.div_const _

omit [IsProbabilityMeasure σ] in
/-- **The comparison at the sites.** -/
theorem sites_compare (hp : ProfileInput σ) (hβ : BrownianLaw D β) {a C : ℝ} {n₀ : ℕ}
    (ha : 0 < a) (hC : 0 < C) (hR : ReplacesWalk σ D a C n₀) (b : J → ℝ) :
    Tendsto (fun n => (∫ Y, maxOver b (siteValues J n Y) ∂σ) -
      ∫ f, maxOver b (atGrid J n f) ∂β) atTop (𝓝 0) := by
  let R : ℝ := 1 + ∑ x : J, |(x : ℝ)|
  have R1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have RJ (x : J) : |(x : ℝ)| ≤ R := by
    have := Finset.single_le_sum (f := fun x : J => |(x : ℝ)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
    simp only [R]
    linarith
  let m : ℝ → ℕ := fun n => ⌈n ^ (2 / 3 : ℝ) * R⌉₊ + 1
  have mt : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ space_tendsto
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := (scale_powers hn).1
    have h := Nat.le_ceil (n ^ (2 / 3 : ℝ) * R)
    simp only [m]
    push_cast
    nlinarith
  have lim : Tendsto (fun n => C * √(R + 2) * (m n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ha).comp mt).const_mul (C * √(R + 2))
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop 1, mt.eventually (eventually_ge_atTop (n₀ : ℝ))] with n hn hm
  have hm' : n₀ ≤ m n := by exact_mod_cast hm
  obtain ⟨hs, hr, e⟩ := scale_powers hn
  have mw := gridWalk_measurable (n ^ (2 / 3 : ℝ))
  have w := gridWalk_walk hβ (by linarith : 0 < n ^ (2 / 3 : ℝ))
  have pw : IsProbabilityMeasure (β.map (gridWalk (n ^ (2 / 3 : ℝ)))) :=
    (Measure.isProbabilityMeasure_map_iff mw.aemeasurable).2 inferInstance
  have grid : ∫ f, maxOver b (atGrid J n f) ∂β =
      ∫ Y, maxOver b (siteValues J n Y) ∂(β.map (gridWalk (n ^ (2 / 3 : ℝ)))) := by
    have ms : Measurable (siteValues J n) := Measurable.of_eval fun j =>
      (measurable_pi_apply (⌊n ^ (2 / 3 : ℝ) * j⌋ : ℤ)).div_const _
    refine Eq.trans ?_ (integral_map (f := fun Y => maxOver b (siteValues J n Y)) mw.aemeasurable
      ((over_continuous b).measurable.comp ms).aestronglyMeasurable).symm
    exact integral_congr_ae (.of_forall fun f => by simp only [atGrid_walk J hn f])
  set s := n ^ (2 / 3 : ℝ) with es
  set r := n ^ (1 / 3 : ℝ) with er
  have hr0 : 0 < r := by linarith
  have em : m n = ⌈s * R⌉₊ + 1 := rfl
  obtain ⟨I, hI, F, hz, ho⟩ := over_offered (fun j : J => ⌊s * j⌋) b hr0
  have sub : I ⊆ radius (m n) := fun z hzI => by
    rw [radius, Finset.mem_Icc]
    rcases hz z hzI with rfl | ⟨j, rfl⟩
    · constructor <;> omega
    · have b1 : |s * j| ≤ ⌈s * R⌉₊ := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s)]
        exact (mul_le_mul_of_nonneg_left (RJ j) (by linarith)).trans (Nat.le_ceil _)
      obtain ⟨b2, b3⟩ := abs_le.1 b1
      constructor
      · rw [Int.le_floor]
        rw [em]
        push_cast
        linarith
      · have : ⌊s * (j : ℝ)⌋ ≤ (⌈s * R⌉₊ : ℤ) := by
          rw [← Int.cast_le (R := ℝ)]
          exact (Int.floor_le _).trans (by exact_mod_cast b3)
        rw [em]
        push_cast
        omega
  obtain ⟨_, _, q⟩ := hR _ w (m n) hm' I hI sub F
  have h1 : ∫ Y, maxOver b (siteValues J n Y) ∂σ = (∫ Y, offered I hI F Y ∂σ) / r := by
    rw [← integral_div]
    exact integral_congr_ae (hp.1.mono fun Y hY => ho Y hY)
  have h2 : ∫ Y, maxOver b (siteValues J n Y) ∂(β.map (gridWalk s)) =
      (∫ Y, offered I hI F Y ∂(β.map (gridWalk s))) / r := by
    rw [← integral_div]
    exact integral_congr_ae (w.1.mono fun Y hY => ho Y hY)
  rw [grid, h1, h2, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
  refine q.trans ?_
  have mle : (m n : ℝ) ≤ r ^ 2 * (R + 2) := by
    have := Nat.ceil_lt_add_one (a := s * R) (by positivity)
    rw [em]
    push_cast
    rw [e]
    nlinarith
  have sq : √(m n : ℝ) ≤ r * √(R + 2) := by
    refine (Real.sqrt_le_sqrt mle).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0.le]
  have p : 0 ≤ (m n : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc C * √(m n : ℝ) * (m n : ℝ) ^ (-a) ≤ C * (r * √(R + 2)) * (m n : ℝ) ^ (-a) := by gcongr
    _ = _ := by ring

/-- The interpolated path and the profile at the sites have the same expected maxima. -/
theorem path_compare (hp : ProfileInput σ) (b : J → ℝ) :
    Tendsto (fun n => (∫ Y, maxOver b (curveValues J (scaledCurve n Y)) ∂σ) -
      ∫ Y, maxOver b (siteValues J n Y) ∂σ) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, C, _, hC, h⟩ := id hp
  have lim : Tendsto (fun n : ℝ => ((Fintype.card J : ℝ) * (1 + C)) / n ^ (1 / 3 : ℝ)) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop height_tendsto
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨_, hr, _⟩ := scale_powers hn
  have hr0 : 0 < n ^ (1 / 3 : ℝ) := by linarith
  have ip (j : J) : Integrable (fun Y => curveValues J (scaledCurve n Y) j) σ :=
    ((scaledCurve_moment hp (j : ℝ)).choose_spec n hn).1
  have o4 (z : ℤ) := (h 1 le_rfl).2 z
  let r := n ^ (1 / 3 : ℝ)
  let z : J → ℤ := fun j => ⌊n ^ (2 / 3 : ℝ) * j⌋
  have ib (j : J) : Integrable (fun Y => (1 + oscillation 1 (z j) Y ^ 4) / r) σ :=
    ((integrable_const _).add (o4 (z j)).1).div_const _
  have vb (j : J) : ∫ Y, (1 + oscillation 1 (z j) Y ^ 4) / r ∂σ ≤ (1 + C) / r := by
    rw [integral_div, integral_add (integrable_const _) (o4 (z j)).1]
    have := (o4 (z j)).2
    simp only [integral_const, probReal_univ, one_smul]
    refine div_le_div_of_nonneg_right ?_ hr0.le
    norm_num at this
    linarith
  have pt (Y : Profile ℝ) (j : J) : |curveValues J (scaledCurve n Y) j - siteValues J n Y j| ≤
      (1 + oscillation 1 (z j) Y ^ 4) / r := by
    have a := interpolated_left Y (n ^ (2 / 3 : ℝ) * j)
    have b := (le_abs_self _).trans (le_one_add_fourth (oscillation 1 (z j) Y))
    rw [curveValues, scaledCurve_apply, scaledPath, siteValues, ← sub_div, abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_right (a.trans b) hr0.le
  rw [Real.norm_eq_abs, ← integral_sub (over_integrable b ip)
    (over_integrable b (siteValues_integrable hp n))]
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    ((over_integrable b ip).sub (over_integrable b (siteValues_integrable hp n))).abs
    (integrable_finsetSum Finset.univ fun j _ => ib j)
    fun Y => (over_near b _ _).trans (Finset.sum_le_sum fun j _ => pt Y j)).trans ?_)
  rw [integral_finsetSum _ fun j _ => ib j]
  refine (Finset.sum_le_sum fun j _ => vb j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

/-- The sites converge to the points, so the limiting path does too. -/
lemma atGrid_tendsto (J : Finset ℝ) (f : C(ℝ, ℝ)) :
    Tendsto (fun n => atGrid J n f) atTop (𝓝 (curveValues J f)) := by
  refine tendsto_pi_nhds.2 fun j => (f.continuous.tendsto (j : ℝ)).comp ?_
  have lim : Tendsto (fun n : ℝ => 1 / n ^ (2 / 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop space_tendsto
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_ lim)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < n ^ (2 / 3 : ℝ) := by linarith [(scale_powers hn).1]
  have a := Int.floor_le (n ^ (2 / 3 : ℝ) * j)
  have b := Int.lt_floor_add_one (n ^ (2 / 3 : ℝ) * j)
  have e : (⌊n ^ (2 / 3 : ℝ) * j⌋ : ℝ) / n ^ (2 / 3 : ℝ) - j =
      (⌊n ^ (2 / 3 : ℝ) * j⌋ - n ^ (2 / 3 : ℝ) * j) / n ^ (2 / 3 : ℝ) := by field_simp
  rw [norm_norm, Real.norm_eq_abs, e, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hs.le

lemma values_continuous (J : Finset ℝ) : Continuous (curveValues J) :=
  continuous_pi fun j => continuous_eval_const (j : ℝ)

/-- **Convergence at finitely many points.** -/
theorem path_values (hp : ProfileInput σ) (hβ : BrownianLaw D β) {a C : ℝ} {n₀ : ℕ}
    (ha : 0 < a) (hC : 0 < C) (hR : ReplacesWalk σ D a C n₀) (J : Finset ℝ)
    [IsProbabilityMeasure (β.map (curveValues J))] :
    TendstoInDistribution (fun n Y => curveValues J (scaledCurve n Y)) atTop id (fun _ => σ)
      (β.map (curveValues J)) := by
  have mv := (values_continuous J).measurable
  have mo : ∀ j : J, ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n →
      Integrable (fun Y => scaledCurve n Y j) σ ∧ ∫ Y, |scaledCurve n Y j| ∂σ ≤ C :=
    fun j => scaledCurve_moment hp j
  choose M hM using mo
  refine tendsto_of_gains (C := ∑ j, |M j|) (fun n => mv.comp (scaledCurve_measurable n)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn j
    refine ⟨(hM j n hn).1, (hM j n hn).2.trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  · intro b h hh
    rw [integral_map mv.aemeasurable (gain_continuous b h).aestronglyMeasurable]
    have g : Tendsto (fun n => ∫ f, offerGain b h (atGrid J n f) ∂β) atTop
        (𝓝 (∫ f, offerGain b h (curveValues J f) ∂β)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => h)
        (.of_forall fun n => ?_) (.of_forall fun n => .of_forall fun f => ?_) (integrable_const _)
        (.of_forall fun f => ((gain_continuous b h).tendsto _).comp (atGrid_tendsto J f))
      · exact ((gain_continuous b h).measurable.comp
          (Measurable.of_eval fun j => measurable_value _)).aestronglyMeasurable
      · obtain ⟨h1, h2⟩ := gain_bounds b hh.le (atGrid J n f)
        rwa [Real.norm_eq_abs, abs_of_nonneg h1]
    have t := (((path_compare hp fun j => b j - h).sub (path_compare hp b)).add
      ((sites_compare hp hβ ha hC hR fun j => b j - h).sub
        (sites_compare hp hβ ha hC hR b))).add g
    simp only [sub_zero, zero_add] at t
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have i1 (c : J → ℝ) := over_integrable c fun j => (hM j n hn).1
    have i2 (c : J → ℝ) := over_integrable c fun j => atGrid_integrable (J := J) hβ hn j
    have e1 : ∫ Y, offerGain b h (curveValues J (scaledCurve n Y)) ∂σ =
        (∫ Y, maxOver (fun j => b j - h) (curveValues J (scaledCurve n Y)) ∂σ) -
          ∫ Y, maxOver b (curveValues J (scaledCurve n Y)) ∂σ := integral_sub (i1 _) (i1 _)
    have e2 : ∫ f, offerGain b h (atGrid J n f) ∂β =
        (∫ f, maxOver (fun j => b j - h) (atGrid J n f) ∂β) - ∫ f, maxOver b (atGrid J n f) ∂β :=
      integral_sub (i2 _) (i2 _)
    rw [e1, e2]
    ring

end TetrominoDeposition.Goe.Scaling
