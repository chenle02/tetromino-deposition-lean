/-
Le Chen. T:goe-flat, unit U8, third part: the two ends of the telescope. Run the second
evolution for the time s and then the first for 1 - s, from a Brownian profile B, and test the
values of B at finitely many sites minus the output at zero by a bounded Lipschitz function.
As s tends to one only the second evolution remains (forward current), and as s tends to zero
only the first (the reversible pair moves the short step to the sites, where the reverse
current is small). Both bounds are uniform in the sites. Book, Chapter 18, where the ends are
done by strong continuity in L²(μ).
-/
module

public import TetrominoDeposition.Goe.EqualCompose

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Equal

/-- A test function: bounded by M and Lipschitz with constant L. -/
structure Test {m : ℕ} (θ : (Fin m → ℝ) → ℝ) (M L : ℝ) : Prop where
  bound : ∀ v, |θ v| ≤ M
  lip : ∀ v w, |θ v - θ w| ≤ L * ‖v - w‖
  nonneg : 0 ≤ L

variable {m : ℕ} {θ : (Fin m → ℝ) → ℝ} {M L : ℝ}

lemma Test.pos (T : Test θ M L) : 0 ≤ M := (abs_nonneg _).trans (T.bound 0)

lemma Test.cont (T : Test θ M L) : Continuous θ :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, T.nonneg⟩) fun v w => by
    rw [Real.dist_eq, dist_eq_norm]; exact T.lip v w).continuous

lemma Test.int (T : Test θ M L) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {U : X → Fin m → ℝ} (hU : AEMeasurable U μ) :
    Integrable (fun x => θ (U x)) μ :=
  .of_bound (T.cont.measurable.comp_aemeasurable hU).aestronglyMeasurable M
    (.of_forall fun _ => T.bound _)

/-- A common shift of the coordinates. -/
lemma Test.shift (T : Test θ M L) (z : Fin m → ℝ) (a b : ℝ) :
    |θ (fun i => z i - a) - θ (fun i => z i - b)| ≤ L * |a - b| := by
  refine (T.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ T.nonneg)
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [show z i - a - (z i - b) = -(a - b) by ring, abs_neg]

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {μ : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- **A last short step can be dropped.** -/
theorem drop_last {k : ℝ → Ω → ℝ → ℝ → ℝ} (sh : Steps P k) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (R : X → ℝ → ℝ),
      Level μ R → Measurable R → ∀ (m : ℕ) (θ : (Fin m → ℝ) → ℝ) (M L : ℝ), Test θ M L →
      ∀ Z : X → Fin m → ℝ, Measurable Z → ∀ a : ℝ, 0 < a → a ≤ 1 →
      |∫ p : Ω × X, θ (fun i => Z p.2 i - fullOutput (k a p.1) (R p.2) 0) ∂P.prod μ -
        ∫ x, θ (fun i => Z x i - R x 0) ∂μ| ≤ L * (C * a ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := current_small sh
  refine ⟨C, hC, fun X _ μ _ R lR mR m θ M L T Z mZ a h0 h1 => ?_⟩
  obtain ⟨i, b⟩ := h X μ R lR a h0 h1
  have mR0 : Measurable fun p : Ω × X => R p.2 0 :=
    (measurable_pi_apply 0).comp (mR.comp measurable_snd)
  have mo : AEMeasurable (fun p : Ω × X => fullOutput (k a p.1) (R p.2) 0) (P.prod μ) := by
    refine (i.aestronglyMeasurable.aemeasurable.add mR0.aemeasurable).congr
      (.of_forall fun p => ?_)
    simp
  have mZ' (j : Fin m) : Measurable fun p : Ω × X => Z p.2 j :=
    (measurable_pi_apply j).comp (mZ.comp measurable_snd)
  have i1 := T.int (μ := P.prod μ) (U := fun p : Ω × X => fun i =>
    Z p.2 i - fullOutput (k a p.1) (R p.2) 0)
    (aemeasurable_pi_iff.2 fun j => (mZ' j).aemeasurable.sub mo)
  have i2 := T.int (μ := P.prod μ) (U := fun p : Ω × X => fun i => Z p.2 i - R p.2 0)
    (aemeasurable_pi_iff.2 fun j => ((mZ' j).sub mR0).aemeasurable)
  have e : ∫ x, θ (fun i => Z x i - R x 0) ∂μ =
      ∫ p : Ω × X, θ (fun i => Z p.2 i - R p.2 0) ∂P.prod μ := by
    rw [integral_fun_snd (μ := P) (ν := μ) fun x => θ fun i => Z x i - R x 0]
    simp
  rw [e, ← integral_sub i1 i2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (i1.sub i2).abs (i.abs.const_mul L) fun p => T.shift _ _ _).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b T.nonneg

variable {Ω₁ Ω₂ S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Q : Measure S} [IsProbabilityMeasure P₁]
  [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q] {K₁ : Ω₁ → Field} {K₂ : Ω₂ → Field}
  {B : S → ℝ → ℝ}

/-- The test of the sites v and the output at zero of the second evolution over the time s
followed by the first over the time t. -/
def mixed (P₁ : Measure Ω₁) (K₁ : Ω₁ → Field) (P₂ : Measure Ω₂) (K₂ : Ω₂ → Field) (Q : Measure S)
    (B : S → ℝ → ℝ) (θ : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) (s t : ℝ) : ℝ :=
  ∫ q : Ω₁ × (Ω₂ × S), θ (fun i => B q.2.2 (v i) - fullOutput (stepsOf K₁ t q.1)
    (fullOutput (stepsOf K₂ s q.2.1) (B q.2.2)) 0) ∂P₁.prod (P₂.prod Q)

/-- The same test for one evolution. -/
def single (P : Measure Ω) (K : Ω → Field) (Q : Measure S) (B : S → ℝ → ℝ)
    (θ : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∫ p : Ω × S, θ (fun i => B p.2 (v i) - fullOutput (stepsOf K t p.1) (B p.2) 0) ∂P.prod Q

omit [IsProbabilityMeasure Q] in
lemma sites_meas (hB : TwoSidedMotion Q B) (v : Fin m → ℝ) :
    Measurable fun σ i => B σ (v i) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply (v i)).comp hB.measurable

/-- Two steps of one evolution test as one step. -/
lemma mixed_self {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field} (e : Evolution P K 2)
    (sh : Steps P (stepsOf K)) (hB : TwoSidedMotion Q B) (T : Test θ M L) (v : Fin m → ℝ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : s + t ≤ 1) :
    mixed P K P K Q B θ v s t = single P K Q B θ v (s + t) := by
  have c := compose e sh hs ht h1 (Level.of_motion hB) hB.measurable
  have mF : Measurable fun w : S × (ℝ → ℝ) => θ fun i => B w.1 (v i) - w.2 0 :=
    T.cont.measurable.comp (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply (v i)).comp (hB.measurable.comp measurable_fst)).sub
        ((measurable_pi_apply 0).comp measurable_snd))
  exact (c.comp mF).integral_eq

/-- **The late end.** -/
theorem late_end (e₂ : Evolution P₂ K₂ 2) (sh₁ : Steps P₁ (stepsOf K₁))
    (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B) (T : Test θ M L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Fin m → ℝ) (s : ℝ), 0 < s → s < 1 →
      |mixed P₁ K₁ P₂ K₂ Q B θ v s (1 - s) - single P₂ K₂ Q B θ v 1| ≤
        C * (1 - s) ^ (1 / 3 : ℝ) := by
  obtain ⟨C₁, h1, d₁⟩ := drop_last sh₁
  obtain ⟨C₂, h2, d₂⟩ := drop_last sh₂
  refine ⟨L * C₁ + L * C₂ + 1, by have := T.nonneg; positivity, fun v s s0 s1 => ?_⟩
  have lR := (Level.of_motion hB).step sh₂ s0 s1.le |>.1
  have mR := motion_out_meas hB sh₂ s0 s1.le
  have mZ : Measurable fun p : Ω₂ × S => fun i => B p.2 (v i) :=
    (sites_meas hB v).comp measurable_snd
  have a₁ := d₁ _ (P₂.prod Q) _ lR mR m θ M L T _ mZ (1 - s) (by linarith) (by linarith)
  have a₂ := d₂ _ (P₂.prod Q) _ lR mR m θ M L T _ mZ (1 - s) (by linarith) (by linarith)
  have c := mixed_self e₂ sh₂ hB T v s0 (sub_pos.2 s1) (by linarith)
  rw [show s + (1 - s) = 1 by ring] at c
  rw [← c]
  have p : 0 ≤ (1 - s) ^ (1 / 3 : ℝ) := by have := s1.le; exact Real.rpow_nonneg (by linarith) _
  have t := abs_sub_le_of_le_of_le a₁ a₂
  refine t.trans ?_
  nlinarith
where
  abs_sub_le_of_le_of_le {x y z a b : ℝ} (h₁ : |x - z| ≤ a) (h₂ : |y - z| ≤ b) :
      |x - y| ≤ a + b := by
    have := abs_sub_le x z y
    rw [abs_sub_comm z y] at this
    linarith

/-! ### The early end -/

lemma reverse_eq (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (x : ℝ) :
    reverseInput k H x = -fullOutput (fun x y => k y x) (fun y => -H y) x := by
  rw [reverseInput, fullOutput, iInf, Real.sInf_def, iSup]
  congr 2
  ext z
  simp only [Set.mem_neg, mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by linarith⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by linarith⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The reverse current is small in probability, uniformly in the site. -/
lemma reverse_small {k : ℝ → Ω → ℝ → ℝ → ℝ}
    (cr : ConfinedMaxima P (transposed k) Q fun σ x => -B σ x) {η : ℝ} (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → u ≤ 1 → ∀ y : ℝ,
      (P.prod Q).real {p | η < |reverseInput (k u p.1) (B p.2) y - B p.2 y|} ≤ η := by
  obtain ⟨C, n, hC, h⟩ := cr
  obtain ⟨ξ, h1, h2⟩ : ∃ ξ : ℝ, 1 ≤ ξ ∧ C * Real.exp (-ξ) ≤ η := by
    have t : Tendsto (fun ξ : ℝ => C * Real.exp (-ξ)) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    rw [mul_zero] at t
    obtain ⟨ξ, a, b⟩ := ((eventually_ge_atTop (1 : ℝ)).and (t.eventually_le_const hη)).exists
    exact ⟨ξ, a, b⟩
  have ξ0 : 0 < ξ := by linarith
  have D0 : 0 < C * ξ ^ n := by positivity
  refine ⟨(η / (C * ξ ^ n)) ^ (3 : ℝ), by positivity, fun u u0 hu u1 y => ?_⟩
  have small : C * u ^ (1 / 3 : ℝ) * ξ ^ n ≤ η := by
    have a : u ^ (1 / 3 : ℝ) ≤ η / (C * ξ ^ n) := by
      refine (Real.rpow_le_rpow u0.le hu (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [le_div_iff₀ D0] at a
    linarith
  have b := h u y ξ u0 u1 h1
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hη.le (((measure_mono ?_).trans b).trans
    (ENNReal.ofReal_le_ofReal h2))
  intro p hp hall
  have c := (hall y ⟨le_rfl, by have := Real.rpow_nonneg u0.le (2 / 3 : ℝ); linarith⟩).2.1
  have e := reverse_eq (k u p.1) (B p.2) y
  change |fullOutput (fun x y => k u p.1 y x) (fun x => -B p.2 x) y - -B p.2 y| ≤ _ at c
  simp only [mem_ofPred_eq] at hp
  rw [e, show ∀ a b : ℝ, -a - b = -(a - -b) from fun a b => by ring, abs_neg] at hp
  linarith

/-- A change of the sites, small in probability, changes the test little. -/
lemma sites_change (T : Test θ M L) {U V : X → Fin m → ℝ} (hU : AEMeasurable U μ)
    (hV : AEMeasurable V μ) {η : ℝ} (hη : 0 < η)
    (h : ∀ i, μ.real {x | η < |U x i - V x i|} ≤ η) :
    |∫ x, θ (U x) ∂μ - ∫ x, θ (V x) ∂μ| ≤ (L + 2 * M * m) * η := by
  let N := toMeasurable μ {x | ∃ i, η < |U x i - V x i|}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have bN : μ.real N ≤ m * η := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def, ofPred_exists]
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    simp
  have M0 := T.pos
  have iN : Integrable (N.indicator fun _ => 2 * M) μ := (integrable_const _).indicator mN
  rw [← integral_sub (T.int hU) (T.int hV)]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono ((T.int hU).sub (T.int hV)).abs ((integrable_const (L * η)).add iN)
    fun x => ?_).trans ?_
  · by_cases hx : x ∈ N
    · have a := T.bound (U x)
      have b := T.bound (V x)
      have c := abs_sub (θ (U x)) (θ (V x))
      have := mul_nonneg T.nonneg hη.le
      simp only [Pi.add_apply, Pi.sub_apply, indicator_of_mem hx]
      linarith
    · simp only [Pi.add_apply, indicator_of_notMem hx, add_zero]
      refine (T.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ T.nonneg)
      refine (pi_norm_le_iff_of_nonneg hη.le).2 fun i => ?_
      by_contra hi
      exact hx (subset_toMeasurable _ _ ⟨i, not_le.1 hi⟩)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) iN, integral_indicator mN]
    simp only [integral_const, probReal_univ, measureReal_restrict_apply_univ,
      smul_eq_mul]
    nlinarith

/-- **The early end.** -/
theorem early_end (e₁ : Evolution P₁ K₁ 2) (sh₁ : Steps P₁ (stepsOf K₁))
    (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B)
    (pr : ReversiblePair P₂ (stepsOf K₂) Q B)
    (cr : ConfinedMaxima P₂ (transposed (stepsOf K₂)) Q fun σ x => -B σ x)
    (T : Test θ M L) {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ ∀ (v : Fin m → ℝ) (s : ℝ), 0 < s → s ≤ s₀ →
      |mixed P₁ K₁ P₂ K₂ Q B θ v s (1 - s) - single P₁ K₁ Q B θ v 1| ≤
        (L + 2 * M * m) * η + η := by
  obtain ⟨C, hC, d⟩ := drop_last sh₁
  obtain ⟨u₀, hu, small⟩ := reverse_small cr hη
  have L0 := T.nonneg
  obtain ⟨u₁, hu₁, small₁⟩ : ∃ u₁ : ℝ, 0 < u₁ ∧ ∀ s, 0 < s → s ≤ u₁ →
      L * (C * s ^ (1 / 3 : ℝ)) ≤ η := by
    refine ⟨(η / (L * C + 1)) ^ (3 : ℝ), by positivity, fun s s0 hs => ?_⟩
    have a : s ^ (1 / 3 : ℝ) ≤ η / (L * C + 1) := by
      refine (Real.rpow_le_rpow s0.le hs (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [le_div_iff₀ (by positivity)] at a
    have := Real.rpow_nonneg s0.le (1 / 3 : ℝ)
    nlinarith
  refine ⟨min (min u₀ u₁) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun v s s0 hs => ?_⟩
  have sa : s ≤ u₀ := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sb : s ≤ u₁ := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have sc : s ≤ 1 / 2 := hs.trans (min_le_right _ _)
  have t0 : 0 < 1 - s := by linarith
  have t1 : 1 - s ≤ 1 := by linarith
  have ev₁ := sh₁ S Q B hB
  have ev₂ := sh₂ S Q B hB
  have ck := ev₁.kernel.continuous (1 - s) t0 t1
  have mk := ev₁.kernel.measurable (1 - s) t0 t1
  let rev : Ω₂ × S → ℝ → ℝ := fun p => reverseInput (stepsOf K₂ s p.1) (B p.2)
  have mrev : Measurable rev := by
    have ct (ω : Ω₂) : Continuous (uncurry fun x y => stepsOf K₂ s ω y x) :=
      (ev₂.kernel.continuous s s0 (by linarith) ω).comp continuous_swap
    have mt : Measurable fun (ω : Ω₂) x y => stepsOf K₂ s ω y x :=
      measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => (measurable_pi_apply x).comp
        ((measurable_pi_apply y).comp (ev₂.kernel.measurable s s0 (by linarith)))
    have e : rev = fun p y => -out (fun x y => stepsOf K₂ s p.1 y x) (fun y => -B p.2 y) y := by
      funext p y
      change reverseInput _ _ _ = _
      rw [reverse_eq]
      exact congrArg Neg.neg (full_eq_out (ct p.1) (hB.continuous p.2).neg y)
    rw [e]
    have o := out_meas (mt.comp measurable_fst) ((measurable_pi_iff.2 fun y =>
      ((measurable_pi_apply y).comp hB.measurable).neg).comp measurable_snd :
        Measurable fun p : Ω₂ × S => fun y => -B p.2 y)
    exact measurable_pi_iff.2 fun y => ((measurable_pi_apply y).comp o).neg
  have mR := motion_out_meas hB sh₂ s0 (by linarith)
  have mB : Measurable fun p : Ω₂ × S => B p.2 := hB.measurable.comp measurable_snd
  -- the reversible pair, with the kernel of the first evolution beside it
  let F : Ω₁ × ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ := fun w =>
    θ fun i => w.2.1 (v i) - out (stepsOf K₁ (1 - s) w.1) w.2.2 0
  have mF : Measurable F := T.cont.measurable.comp (measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply (v i)).comp (measurable_fst.comp measurable_snd)).sub
      ((measurable_pi_apply 0).comp (out_meas (mk.comp measurable_fst)
        (measurable_snd.comp measurable_snd))))
  let f : Ω₂ × S → (ℝ → ℝ) × (ℝ → ℝ) := fun p => (B p.2, fullOutput (stepsOf K₂ s p.1) (B p.2))
  let g : Ω₂ × S → (ℝ → ℝ) × (ℝ → ℝ) :=
    fun p => (fun x => rev p x - rev p 0, fun y => B p.2 y - rev p 0)
  have mf : Measurable f := mB.prodMk mR
  have mrev0 : Measurable fun p => rev p 0 := (measurable_pi_apply 0).comp mrev
  have mg : Measurable g :=
    (measurable_pi_iff.2 fun x => ((measurable_pi_apply x).comp mrev).sub mrev0).prodMk
      (measurable_pi_iff.2 fun y => ((measurable_pi_apply y).comp mB).sub mrev0)
  have law := map_pair (P := P₁) mf mg (pr s s0 (by linarith)).map_eq
  have swap : ∫ q : Ω₁ × (Ω₂ × S), F (q.1, f q.2) ∂P₁.prod (P₂.prod Q) =
      ∫ q : Ω₁ × (Ω₂ × S), F (q.1, g q.2) ∂P₁.prod (P₂.prod Q) := by
    have a := integral_map (μ := P₁.prod (P₂.prod Q)) (f := F)
      (φ := fun q : Ω₁ × (Ω₂ × S) => (q.1, f q.2))
      (measurable_fst.prodMk (mf.comp measurable_snd)).aemeasurable mF.aestronglyMeasurable
    have b := integral_map (μ := P₁.prod (P₂.prod Q)) (f := F)
      (φ := fun q : Ω₁ × (Ω₂ × S) => (q.1, g q.2))
      (measurable_fst.prodMk (mg.comp measurable_snd)).aemeasurable mF.aestronglyMeasurable
    rw [← a, ← b, law]
  have lR := ((Level.of_motion hB).step sh₂ s0 (by linarith)).1
  have lB : Level (P₂.prod Q) fun p : Ω₂ × S => B p.2 := by
    refine Level.of_motion (motion_of_law hB mB (fun p => hB.continuous p.2)
      (fun p => hB.pinned p.2) ?_)
    have := (measurePreserving_snd (μ := P₂) (ν := Q)).map_eq
    conv_rhs => rw [← this]
    rw [Measure.map_map hB.measurable measurable_snd]
    rfl
  have s1 : mixed P₁ K₁ P₂ K₂ Q B θ v s (1 - s) =
      ∫ q : Ω₁ × (Ω₂ × S), F (q.1, f q.2) ∂P₁.prod (P₂.prod Q) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_snd (P := P₁) lR.cont] with q hq
    simp only [F, f]
    rw [full_eq_out (ck q.1) hq]
  let A : Ω₁ × (Ω₂ × S) → ℝ := fun q => fullOutput (stepsOf K₁ (1 - s) q.1) (B q.2.2) 0
  have mA : Measurable A := by
    have e : A = fun q => out (stepsOf K₁ (1 - s) q.1) (B q.2.2) 0 :=
      funext fun q => full_eq_out (ck q.1) (hB.continuous q.2.2) 0
    rw [e]
    exact (measurable_pi_apply 0).comp (out_meas (mk.comp measurable_fst)
      (mB.comp measurable_snd))
  have s2 : ∫ q : Ω₁ × (Ω₂ × S), F (q.1, g q.2) ∂P₁.prod (P₂.prod Q) =
      ∫ q : Ω₁ × (Ω₂ × S), θ (fun i => rev q.2 (v i) - A q) ∂P₁.prod (P₂.prod Q) := by
    refine integral_congr_ae ?_
    filter_upwards [(lB.step sh₁ t0 t1).2] with q hq
    simp only [F, g]
    refine congrArg θ (funext fun i => ?_)
    have c : Continuous fun y => B q.2.2 y - rev q.2 0 :=
      (hB.continuous q.2.2).sub continuous_const
    rw [← full_eq_out (ck q.1) c]
    have := full_add (hq 0) (-rev q.2 0)
    simp only [← sub_eq_add_neg] at this
    rw [this]
    simp only [A]
    ring
  have mU : Measurable fun q : Ω₁ × (Ω₂ × S) => fun i : Fin m => rev q.2 (v i) - A q :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply (v i)).comp (mrev.comp measurable_snd)).sub mA
  have mV : Measurable fun q : Ω₁ × (Ω₂ × S) => fun i : Fin m => B q.2.2 (v i) - A q :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply (v i)).comp (mB.comp measurable_snd)).sub mA
  have s3 := sites_change (μ := P₁.prod (P₂.prod Q)) T mU.aemeasurable mV.aemeasurable hη
    fun i => by
      have b := small s s0 sa (by linarith) (v i)
      refine le_trans (le_of_eq ?_) b
      have ms : MeasurableSet {p : Ω₂ × S | η < |rev p (v i) - B p.2 (v i)|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((measurable_pi_apply (v i)).comp mrev).sub ((measurable_pi_apply (v i)).comp mB)))
      have q := (measurePreserving_snd (μ := P₁) (ν := P₂.prod Q)).measureReal_preimage
        ms.nullMeasurableSet
      refine Eq.trans (congrArg _ ?_) q
      ext z
      simp only [mem_ofPred_eq, mem_preimage]
      rw [show rev z.2 (v i) - A z - (B z.2.2 (v i) - A z) = rev z.2 (v i) - B z.2.2 (v i) by ring]
  -- the second evolution has gone; the first runs on to time one
  have s4 : ∫ q : Ω₁ × (Ω₂ × S), θ (fun i => B q.2.2 (v i) - A q) ∂P₁.prod (P₂.prod Q) =
      single P₁ K₁ Q B θ v (1 - s) := by
    have mp : MeasurePreserving (fun q : Ω₁ × (Ω₂ × S) => (q.1, q.2.2))
        (P₁.prod (P₂.prod Q)) (P₁.prod Q) :=
      (MeasurePreserving.id P₁).prod measurePreserving_snd
    rw [single, ← mp.map_eq, integral_map mp.measurable.aemeasurable]
    have mo := motion_out_meas hB sh₁ t0 t1
    exact (T.cont.measurable.comp (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply (v i)).comp (hB.measurable.comp measurable_snd)).sub
        ((measurable_pi_apply 0).comp mo))).aestronglyMeasurable
  have s5 := d _ (P₁.prod Q) _ ((Level.of_motion hB).step sh₁ t0 t1).1
    (motion_out_meas hB sh₁ t0 t1) m θ M L T _
    ((sites_meas hB v).comp (measurable_snd : Measurable (Prod.snd : Ω₁ × S → S))) s s0
    (by linarith)
  have s6 := mixed_self e₁ sh₁ hB T v t0 s0 (by linarith)
  rw [show 1 - s + s = 1 by ring] at s6
  have s7 : |single P₁ K₁ Q B θ v 1 - single P₁ K₁ Q B θ v (1 - s)| ≤ η := by
    rw [← s6]
    exact s5.trans (small₁ s s0 sb)
  rw [s4] at s3
  rw [s1, swap, s2]
  have z := abs_sub_le (∫ q : Ω₁ × (Ω₂ × S), θ (fun i => rev q.2 (v i) - A q)
    ∂P₁.prod (P₂.prod Q)) (single P₁ K₁ Q B θ v (1 - s)) (single P₁ K₁ Q B θ v 1)
  rw [abs_sub_comm (single P₁ K₁ Q B θ v (1 - s))] at z
  linarith

end TetrominoDeposition.Goe.Equal
