/-
Le Chen. T:sh-order, Q3 (E3 of P:sh-equilibrium). A stationary law ν which attains a slope e
in the strictly convex band, and the line of slope e, run on the same clocks: their bonds come
together in probability. Outside rare events both bonds are between those of the lines of
slope e - δ and e + δ, whose means differ by 2δ. The profile of law ν is near the line of
slope e on windows by `Equilibrium.spatial_uniform`. The book compares two ages; here the law
ν is run itself, so the limit holds for every law which attains the slope. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Strict.StepTail
public import TetrominoDeposition.Sh.Strict.Slopes
public import TetrominoDeposition.Sh.Strict.AgeGap
public import TetrominoDeposition.Sh.AnchorStrictTarget
public import TetrominoDeposition.Sh.Equilibrium.Uniform
public import TetrominoDeposition.Sh.Equilibrium.Replace

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Strict

open Graphical Cell _root_.TetrominoDeposition.Speed Equilibrium

universe u

/-- Between two slopes of the band there is a margin. -/
lemma Bent.margin {g g' : ℝ → ℝ} {lo hi C β : ℝ} (h : Bent g g' lo hi C β) (hC : 0 < C)
    (hβ : 0 < β) {e e' : ℝ} (he : e ∈ Icc lo hi) (he' : e' ∈ Icc lo hi) (l : e < e') :
    ∃ b σ η : ℝ, b ∈ Icc lo hi ∧ 0 < η ∧ η ≤ 1 ∧ Margin g e b e' σ η := by
  set b := (e + e') / 2 with hb
  have l1 : e < b := by rw [hb]; linarith
  have l2 : b < e' := by rw [hb]; linarith
  have bm : b ∈ Icc lo hi := ⟨he.1.trans l1.le, l2.le.trans he'.2⟩
  have d1 : 0 < |g' e - g' b| := abs_pos.2 (sub_ne_zero.2 (h.strict he bm l1).ne)
  have d2 : 0 < |g' e' - g' b| := abs_pos.2 (sub_ne_zero.2 (h.strict bm he' l2).ne')
  have k1 := h.gap hC hβ bm he d1 rfl
  have k2 := h.gap hC hβ bm he' d2 rfl
  set x := |g' e - g' b| / 2 * (|g' e - g' b| / (2 * C)) ^ β⁻¹
  set y := |g' e' - g' b| / 2 * (|g' e' - g' b| / (2 * C)) ^ β⁻¹
  have x0 : 0 < x := by positivity
  have y0 : 0 < y := by positivity
  have m1 := min_le_left (min x y) 1
  have m2 := min_le_left x y
  have m3 := min_le_right x y
  exact ⟨b, g' b, min (min x y) 1, bm, lt_min (lt_min x0 y0) one_pos, min_le_right _ _,
    l1, l2, by linarith, by linarith⟩

variable {e : ℝ} {ν : Measure (Profile ℝ)}

/-- The increments of an attaining law are integrable with one bound. -/
lemma attains_moderate [IsProbabilityMeasure ν] (h : AnchorAttains.{u} e ν) :
    ∃ B : ℝ≥0, (⟨ν, inferInstance⟩ : ProbabilityMeasure (Profile ℝ)) ∈ Moderate B := by
  obtain ⟨-, h0, hs, hi, -, -⟩ := h
  have f : ∫⁻ p, ‖p 1‖ₑ ∂ν ≠ ⊤ := (hi 1).2.ne
  refine ⟨(∫⁻ p, ‖p 1‖ₑ ∂ν).toNNReal, h0, fun j => ?_⟩
  rw [ENNReal.coe_toNNReal f]
  have m : Measurable fun p : Profile ℝ => ‖p 1‖ₑ := (measurable_pi_apply 1).eNorm
  have k := (hs j).lintegral_comp m.aemeasurable
  refine le_of_eq (Eq.trans (lintegral_congr fun p => ?_) k)
  change ‖p (j+1) - p j‖ₑ = ‖p (1+j) - p (0+j)‖ₑ
  rw [zero_add, add_comm 1 j]

/-- **Closeness to the line.** The mean spread about the line of slope e is o(m). -/
lemma attains_spread [IsProbabilityMeasure ν] (h : AnchorAttains.{u} e ν) :
    (∀ m, Integrable (fun p => spread e m p) ν) ∧
      Tendsto (fun m : ℕ => (∫ p, spread e m p ∂ν) / m) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := attains_moderate h
  obtain ⟨-, h0, hs, hi, av, -⟩ := h
  obtain ⟨A, -, iA, -, -, cv, sp, lim⟩ := spatial_uniform hB fun d => (hs d).map_eq
  change Integrable A ν at iA
  change Tendsto (fun n : ℕ => ∫ p, |p n / n - A p| ∂ν) atTop (𝓝 0) at cv
  change ∀ m, Integrable (fun p => spread (A p) m p) ν at sp
  change Tendsto (fun m : ℕ => (∫ p, spread (A p) m p ∂ν) / m) atTop (𝓝 0) at lim
  have z : ∫ p, |A p - e| ∂ν = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using cv.add av) fun n => ?_)
      (integral_nonneg fun _ => abs_nonneg _)
    have i1 : Integrable (fun p : Profile ℝ => |p n / n - A p|) ν :=
      (((hi n).div_const _).sub iA).abs
    have i2 : Integrable (fun p : Profile ℝ => |p n / n - e|) ν :=
      (((hi n).div_const _).sub (integrable_const _)).abs
    rw [← integral_add i1 i2]
    refine integral_mono (iA.sub (integrable_const _)).abs (i1.add i2) fun p => ?_
    have := abs_sub_le (A p) (p n / n) e
    rw [abs_sub_comm (A p) (p n / n)] at this
    exact this
  have ae : ∀ᵐ p ∂ν, A p = e := by
    have := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
      (iA.sub (integrable_const e)).abs).1 z
    filter_upwards [this] with p hp
    exact sub_eq_zero.1 (abs_eq_zero.1 hp)
  have c (m : ℕ) : (fun p => spread (A p) m p) =ᵐ[ν] fun p => spread e m p :=
    ae.mono fun p hp => by simp only [hp]
  exact ⟨fun m => (sp m).congr (c m), lim.congr fun m => by rw [integral_congr_ae (c m)]⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g g' : ℝ → ℝ}

/-- The difference of the bonds of the line and of the profile of law ν. -/
def pastGap (N : Ω → Counts) (e : ℝ) (i : ℤ) (t : Time) (z : Profile ℝ × Ω) : ℝ :=
  anchorBond N t e i z.2 - grad (run 1 (N z.2) full 0 z.1 t) i

lemma slab_snd [IsProbabilityMeasure ν] (B : Set Ω) :
    (ν.prod P).real {z | z.2 ∈ B} = P.real B := by
  have : {z : Profile ℝ × Ω | z.2 ∈ B} = univ ×ˢ B := by ext; simp
  rw [this, measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]

lemma slab_fst [IsProbabilityMeasure ν] (B : Set (Profile ℝ)) :
    (ν.prod P).real {z : Profile ℝ × Ω | z.1 ∈ B} = ν.real B := by
  have : {z : Profile ℝ × Ω | z.1 ∈ B} = B ×ˢ univ := by ext; simp
  rw [this, measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]

/-- The mean bond is the slope. -/
lemma bond_mean (hg : SpeedIs.{u} g) (hN : Clocks P N) (t : Time) (v : ℝ) :
    Integrable (anchorBond N t v 0) P ∧ ∫ ω, anchorBond N t v 0 ω ∂P = v := by
  have hi := (hg Ω P N hN).2.1
  refine ⟨bond_integrable scoreMaxima hN hi t v 0, ?_⟩
  have k : ∫ ω, anchorBond N t v 0 ω ∂P =
      ∫ ω, flowOf (N ω) (line v) t (0+1) ∂P - ∫ ω, flowOf (N ω) (line v) t 0 ∂P :=
    integral_sub (height_integrable scoreMaxima hN hi t v (0+1))
      (height_integrable scoreMaxima hN hi t v 0)
  rw [k, height_site pathMaxima scoreMaxima hN hi, height_site pathMaxima scoreMaxima hN hi]
  push_cast
  ring

omit [MeasurableSpace Ω] in
/-- **The sandwich.** Off the failures and near the line, both bonds are between two lines. -/
theorem past_sandwich {ω : Ω} {p : Profile ℝ} (hn : good (N ω)) (hd : exactDepth (N ω)) {t : Time}
    (ht : 0 < t) {δ b₁ b₂ σ₁ σ₂ η₁ η₂ η : ℝ} (hδ : 0 ≤ δ) (h1 : 0 < η₁) (h2 : 0 < η₂)
    (hη1 : η ≤ η₁) (hη2 : η ≤ η₂)
    (m1 : Margin g (e-δ) b₁ e σ₁ η₁) (m2 : Margin g e b₂ (e+δ) σ₂ η₂)
    (f1 : ω ∉ Fails N g t η₁ (e-δ) b₁ e) (f2 : ω ∉ Fails N g t η₂ e b₂ (e+δ))
    (hp : spread e (reachOf t) p ≤ t * η / 5) :
    |pastGap N e 0 t (p, ω)| ≤ anchorBond N t (e+δ) 0 ω - anchorBond N t (e-δ) 0 ω := by
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have near {κ : ℝ} (hκ : t * η / 5 ≤ κ) : Near p e 0 κ (reachOf t) := fun j hj => by
    rw [add_zero]
    exact (near_spread e p hj).trans (hp.trans hκ)
  have o1 := order_of_tests hn hd ht h1 m1 f1 (near_line (e-δ) (t*η₁/5) (by positivity) _)
    (near (by gcongr))
  have o2 := order_of_tests hn hd ht h2 m2 f2 (near (by gcongr))
    (near_line (e+δ) (t*η₂/5) (by positivity) _)
  have o3 := line_order hn t (show e - δ ≤ e by linarith) 0
  have o4 := line_order hn t (show e ≤ e + δ by linarith) 0
  change grad (flowOf (N ω) (line (e-δ)) t) 0 ≤ _ at o1
  change _ ≤ grad (flowOf (N ω) (line (e+δ)) t) 0 at o2
  change |grad (flowOf (N ω) (line e) t) 0 - grad (flowOf (N ω) p t) 0| ≤
    grad (flowOf (N ω) (line (e+δ)) t) 0 - grad (flowOf (N ω) (line (e-δ)) t) 0
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- (2+t)² e^{-ct} tends to zero. -/
lemma decay (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : Time => C * (2 + (t:ℝ))^2 * Real.exp (-(c * t))) atTop (𝓝 0) := by
  have k (n : ℕ) : Tendsto (fun x : ℝ => x^n * Real.exp (-(c * x))) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n |>.comp
      (tendsto_id.const_mul_atTop hc)
    have := this.const_mul ((c^n)⁻¹)
    rw [mul_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp, id, mul_pow]
    field_simp
  have s := (((k 2).add ((k 1).const_mul 4)).add ((k 0).const_mul 4)).const_mul C
  simp only [mul_zero, add_zero] at s
  refine (s.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr fun t => ?_
  simp only [Function.comp, id]
  ring

/-- **The bonds come together in probability.** -/
theorem past_measure (hC : AnchorConcentration.{u}) (hg : SpeedIs.{u} g) {h K β : ℝ}
    (hb : Bent g g' (-h) h K β) (hK : 0 < K) (hβ : 0 < β) (heh : |e| < h)
    [IsProbabilityMeasure ν] (hν : AnchorAttains.{u} e ν) (hN : Clocks P N) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => (ν.prod P).real {z | ε < |pastGap N e 0 t z|}) atTop (𝓝 0) := by
  obtain ⟨iS, lS⟩ := attains_spread hν
  obtain ⟨C, c, hC0, hc, -, H⟩ := fails_tail hC hg ((abs_nonneg e).trans heh.le) (A := 0) le_rfl
  rw [Metric.tendsto_atTop]
  intro θ hθ
  -- the width of the sandwich
  set δ := min ((h - |e|)/2) (θ*ε/12) with hδd
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have d1 : δ ≤ (h - |e|)/2 := min_le_left _ _
  have d2 : δ ≤ θ*ε/12 := min_le_right _ _
  obtain ⟨e1, e2⟩ := abs_lt.1 heh
  have e3 := neg_abs_le e
  have e4 := le_abs_self e
  have me : e ∈ Icc (-h) h := ⟨e1.le, e2.le⟩
  have ml : e - δ ∈ Icc (-h) h := ⟨by linarith, by linarith⟩
  have mr : e + δ ∈ Icc (-h) h := ⟨by linarith, by linarith⟩
  obtain ⟨b₁, σ₁, η₁, mb1, h1, h1', m1⟩ := hb.margin hK hβ ml me (by linarith)
  obtain ⟨b₂, σ₂, η₂, mb2, h2, h2', m2⟩ := hb.margin hK hβ me mr (by linarith)
  set η := min η₁ η₂ with hη
  have η0 : 0 < η := lt_min h1 h2
  -- the three rare events
  have r1 := (tendsto_order.1 (decay C (show 0 < c * η₁^2 by positivity))).2 (θ/6) (by positivity)
  have r2 := (tendsto_order.1 (decay C (show 0 < c * η₂^2 by positivity))).2 (θ/6) (by positivity)
  have r3 : ∀ᶠ t : Time in atTop, (∫ p, spread e (reachOf t) p ∂ν) / (reachOf t : ℕ) <
      θ * η / 360 := by
    have q : Tendsto reachOf atTop atTop := by
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_nat_ceil_atTop.comp
        (NNReal.tendsto_coe_atTop.2 tendsto_id))
      simp only [Function.comp, id, reachOf]
      have : ⌈(t:ℝ)⌉₊ ≤ ⌈10*(t:ℝ)⌉₊ := Nat.ceil_mono (by linarith [t.coe_nonneg])
      omega
    exact (tendsto_order.1 (lS.comp q)).2 _ (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((r1.and r2).and (r3.and (eventually_ge_atTop (1:Time))))
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨⟨r1, r2⟩, r3, t1⟩ := hT t ht
  have t1' : (1:ℝ) ≤ t := by exact_mod_cast t1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let Δ : Ω → ℝ := fun ω => anchorBond N t (e+δ) 0 ω - anchorBond N t (e-δ) 0 ω
  have iΔ : Integrable Δ P := (bond_mean hg hN t (e+δ)).1.sub (bond_mean hg hN t (e-δ)).1
  have eΔ : ∫ ω, Δ ω ∂P = 2*δ := by
    have : ∫ ω, Δ ω ∂P = _ := integral_sub (bond_mean hg hN t (e+δ)).1 (bond_mean hg hN t (e-δ)).1
    rw [this, (bond_mean hg hN t _).2, (bond_mean hg hN t _).2]; ring
  have pΔ : 0 ≤ᵐ[P] Δ := by
    filter_upwards [search_event hN] with ω hω
    exact sub_nonneg.2 (line_order hω.1 t (show e - δ ≤ e + δ by linarith) 0)
  have q1 : P.real {ω | ε ≤ Δ ω} ≤ θ/6 := by
    have := mul_meas_ge_le_integral_of_nonneg pΔ iΔ ε
    rw [eΔ] at this
    refine le_of_mul_le_mul_left (this.trans ?_) hε
    linarith
  have bd {b : ℝ} (hb : b ∈ Icc (-h) h) : |b| ≤ h := abs_le.2 hb
  have ff (η' : ℝ) (h0 : 0 < η') (h1 : η' ≤ 1) := (H Ω P N hN 0 t t1 (by simp) η' h0 h1).1
  have q2 : P.real (Fails N g t η₁ (e-δ) b₁ e) ≤ θ/6 := by
    refine (ff η₁ h1 h1' _ _ _ (bd ml) (bd mb1) (bd me)).trans ?_
    rw [show c * (t * η₁^2) = c * η₁^2 * t by ring]
    exact r1.le
  have q3 : P.real (Fails N g t η₂ e b₂ (e+δ)) ≤ θ/6 := by
    refine (ff η₂ h2 h2' _ _ _ (bd me) (bd mb2) (bd mr)).trans ?_
    rw [show c * (t * η₂^2) = c * η₂^2 * t by ring]
    exact r2.le
  have q4 : ν.real {p | t*η/5 ≤ spread e (reachOf t) p} ≤ θ/6 := by
    have k := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun p => spread_nonneg e (reachOf t) p) (iS (reachOf t)) (t*η/5)
    have R0 : (0:ℝ) < (reachOf t : ℕ) := by simp only [reachOf]; positivity
    have R1 : ((reachOf t : ℕ) : ℝ) ≤ 12 * t := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 10 * (t:ℝ) by positivity)
      simp only [reachOf]
      push_cast
      linarith
    rw [div_lt_iff₀ R0] at r3
    have k2 : θ * η / 360 * (reachOf t : ℕ) ≤ θ * η / 360 * (12 * t) :=
      mul_le_mul_of_nonneg_left R1 (by positivity)
    refine le_of_mul_le_mul_left ((k.trans (r3.le.trans k2)).trans (le_of_eq ?_))
      (show 0 < t * η / 5 by positivity)
    ring
  let G : Set Ω := {ω | ¬ (good (N ω) ∧ exactDepth (N ω))}
  have hG : P.real G = 0 := by
    rw [measureReal_def, show P G = 0 from search_event hN]; simp
  have sub : {z : Profile ℝ × Ω | ε < |pastGap N e 0 t z|} ⊆
      {z | z.2 ∈ ({ω | ε ≤ Δ ω} ∪ Fails N g t η₁ (e-δ) b₁ e) ∪
        (Fails N g t η₂ e b₂ (e+δ) ∪ G)} ∪ {z | z.1 ∈ {p | t*η/5 ≤ spread e (reachOf t) p}} := by
    intro z hz
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, G, not_not] at hcon
    obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := hcon
    have k := past_sandwich (p := z.1) c4.1 c4.2 (lt_of_lt_of_le zero_lt_one t1) hδ.le h1 h2
      (min_le_left _ _) (min_le_right _ _) m1 m2 c2 c3 c5.le
    exact absurd (hz.trans_le k) (not_lt.2 c1.le)
  refine lt_of_le_of_lt ((measureReal_mono sub).trans (measureReal_union_le _ _)) ?_
  rw [slab_snd, slab_fst]
  have u1 := measureReal_union_le (μ := P) ({ω | ε ≤ Δ ω} ∪ Fails N g t η₁ (e-δ) b₁ e)
    (Fails N g t η₂ e b₂ (e+δ) ∪ G)
  have u2 := measureReal_union_le (μ := P) {ω | ε ≤ Δ ω} (Fails N g t η₁ (e-δ) b₁ e)
  have u3 := measureReal_union_le (μ := P) (Fails N g t η₂ e b₂ (e+δ)) G
  linarith

end TetrominoDeposition.Sh.Strict
