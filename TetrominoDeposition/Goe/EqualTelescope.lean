/-
Le Chen. T:goe-flat, unit U8, fourth part: the telescope. The pairing of L:goe-step is the
average over the shift of the test of the sites and the output (the common level is integrated
first). The error of one short step, summed over about 1/h steps, tends to zero, so the
pairing does not depend on the time at which the evolution changes. With the two ends this
gives the same tests at time one for both evolutions, first with the average over the shift
and then without. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.EqualEnds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Equal

/-! ### The common level is integrated -/

/-- The product of two tests, integrated over the common level. -/
def overLevel {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (ψ : ℝ → ℝ) (w : Fin m → ℝ) : ℝ :=
  ∫ ζ : ℝ, φ (fun i => w i + ζ) * ψ ζ

variable {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {ψ : ℝ → ℝ}

lemma overLevel_test (hψ : ∃ L : ℝ≥0, LipschitzWith L ψ) (cψ : HasCompactSupport ψ)
    (hφ : ∃ L : ℝ≥0, LipschitzWith L φ) (cφ : HasCompactSupport φ) :
    ∃ M L : ℝ, Test (overLevel φ ψ) M L := by
  obtain ⟨L, hψ⟩ := hψ
  obtain ⟨L', hφ⟩ := hφ
  obtain ⟨M, hM⟩ := cφ.exists_bound_of_continuous hφ.continuous
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have i : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport cψ
  have ip (w : Fin m → ℝ) : Integrable fun ζ : ℝ => φ (fun i => w i + ζ) * ψ ζ :=
    i.bdd_mul (c := M) (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun ζ => hM _)
  refine ⟨M * ∫ ζ, |ψ ζ|, L' * ∫ ζ, |ψ ζ|, fun w => ?_, fun w w' => ?_, by positivity⟩
  · refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono (ip w).abs (i.abs.const_mul M) fun ζ => ?_
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  · rw [overLevel, overLevel, ← integral_sub (ip w) (ip w')]
    refine abs_integral_le_integral_abs.trans ?_
    rw [mul_right_comm, ← integral_const_mul]
    refine integral_mono ((ip w).sub (ip w')).abs (i.abs.const_mul _) fun ζ => ?_
    simp only [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := hφ.dist_le_mul (fun i => w i + ζ) (fun i => w' i + ζ)
    rw [Real.dist_eq, dist_eq_norm] at this
    refine this.trans_eq ?_
    congr 2
    funext i
    simp

/-- Only the differences between the sites and the output matter. -/
lemma overLevel_eq (b : Fin m → ℝ) (a : ℝ) :
    ∫ ζ : ℝ, φ (fun i => b i + ζ) * ψ (a + ζ) = overLevel φ ψ fun i => b i - a := by
  rw [overLevel, ← integral_add_left_eq_self (fun ζ => φ (fun i => b i - a + ζ) * ψ ζ) a]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only
  congr 2
  funext i
  ring

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {μ : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- A constant passes through a step, for all constants together. -/
lemma Level.add {k : ℝ → Ω → ℝ → ℝ → ℝ} {R : X → ℝ → ℝ} (h : Level μ R) (sh : Steps P k) {a : ℝ}
    (h0 : 0 < a) (h1 : a ≤ 1) : ∀ᵐ p ∂P.prod μ, ∀ c : ℝ,
      (fullOutput (k a p.1) fun x => R p.2 x + c) =
        fun y => fullOutput (k a p.1) (R p.2) y + c := by
  filter_upwards [(h.step sh h0 h1).2] with p hp c
  exact funext fun y => full_add (hp y) c

variable {Ω₁ Ω₂ Ω₀ S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₀]
  [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₀ : Measure Ω₀} {Q : Measure S}
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₀]
  [IsProbabilityMeasure Q] {B : S → ℝ → ℝ}

/-- The uniform law of the shift. -/
def shiftLaw (j : ℕ) : Measure ℝ := (j : ℝ≥0∞) • volume.restrict (Icc (0 : ℝ) (1 / j))

lemma shiftLaw_prob {j : ℕ} (hj : 1 ≤ j) : IsProbabilityMeasure (shiftLaw j) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  refine ⟨?_⟩
  rw [shiftLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul j0.le,
    mul_one_div_cancel j0.ne', ENNReal.ofReal_one]

/-- The variables of the pairing in the order shift, kernels from last to first, input, level. -/
lemma reorder (j : ℕ) [IsProbabilityMeasure (shiftLaw j)] : MeasurePreserving
    (fun w : ℝ × ((Ω₁ × (Ω₀ × (Ω₂ × S))) × ℝ) =>
      (((w.2.2, w.1), ((w.2.1.1, w.2.1.2.1, w.2.1.2.2.1), w.2.1.2.2.2)) :
        (ℝ × ℝ) × (Ω₁ × Ω₀ × Ω₂) × S))
    ((shiftLaw j).prod ((P₁.prod (P₀.prod (P₂.prod Q))).prod volume))
    (testMeasure P₁ P₀ P₂ Q j) := by
  have a := (MeasurePreserving.id (shiftLaw j)).prod (Measure.measurePreserving_swap
    (μ := P₁.prod (P₀.prod (P₂.prod Q))) (ν := (volume : Measure ℝ)))
  have b := (measurePreserving_prodAssoc (shiftLaw j) (volume : Measure ℝ)
    (P₁.prod (P₀.prod (P₂.prod Q)))).symm
  have c := (measurePreserving_prodAssoc P₁ (P₀.prod P₂) Q).symm.comp
    ((MeasurePreserving.id P₁).prod (measurePreserving_prodAssoc P₀ P₂ Q).symm)
  have d := (Measure.measurePreserving_swap (μ := shiftLaw j)
    (ν := (volume : Measure ℝ))).prod c
  exact d.comp (b.comp a)

/-- **The pairing of L:goe-step** without the level. -/
theorem pairing_eq {k₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ} {k : ℝ → Ω₀ → ℝ → ℝ → ℝ} {k₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ}
    (hB : TwoSidedMotion Q B) (sh₁ : Steps P₁ k₁) (sh : Steps P₀ k) (sh₂ : Steps P₂ k₂)
    {s h t : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1)
    (x : Fin m → ℚ) {j : ℕ} (hj : 1 ≤ j)
    (i : Integrable (testProduct k₁ k k₂ B ψ φ x s h t) (testMeasure P₁ P₀ P₂ Q j)) :
    ∫ q, testProduct k₁ k k₂ B ψ φ x s h t q ∂testMeasure P₁ P₀ P₂ Q j =
      ∫ δ, ∫ z : Ω₁ × (Ω₀ × (Ω₂ × S)), overLevel φ ψ (fun i => B z.2.2.2 (x i + δ) -
        fullOutput (k₁ t z.1) (fullOutput (k h z.2.1) (fullOutput (k₂ s z.2.2.1) (B z.2.2.2))) 0)
        ∂P₁.prod (P₀.prod (P₂.prod Q)) ∂shiftLaw j := by
  have := shiftLaw_prob hj
  have r := reorder (P₁ := P₁) (P₀ := P₀) (P₂ := P₂) (Q := Q) j
  have i' := r.integrable_comp_of_integrable i
  have l0 := Level.of_motion hB
  have l1 := (l0.step sh₂ s0 s1).1
  have l2 := (l1.step sh h0 h1).1
  have e : ∀ᵐ z ∂P₁.prod (P₀.prod (P₂.prod Q)), ∀ ζ : ℝ,
      fullOutput (k₁ t z.1) (fullOutput (k h z.2.1) (fullOutput (k₂ s z.2.2.1)
        fun y => B z.2.2.2 y + ζ)) 0 = fullOutput (k₁ t z.1) (fullOutput (k h z.2.1)
          (fullOutput (k₂ s z.2.2.1) (B z.2.2.2))) 0 + ζ := by
    filter_upwards [l2.add sh₁ t0 t1, ae_snd (P := P₁) (l1.add sh h0 h1),
      ae_snd (P := P₁) (ae_snd (P := P₀) (l0.add sh₂ s0 s1))] with z a b c ζ
    rw [c ζ, b ζ, a ζ]
  rw [← r.map_eq, integral_map r.measurable.aemeasurable (by rw [r.map_eq]; exact i.1)]
  refine (integral_prod _ i').trans (integral_congr_ae ?_)
  filter_upwards [i'.prod_right_ae] with δ hδ
  refine (integral_prod _ hδ).trans (integral_congr_ae ?_)
  filter_upwards [e] with z hz
  rw [← overLevel_eq]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [testProduct, Function.comp_apply]
  rw [hz ζ]

/-! ### The middle step joins one of its neighbours -/

variable {K₁ : Ω₁ → Field} {K₂ : Ω₂ → Field} {θ : (Fin m → ℝ) → ℝ} {M L : ℝ}

/-- The middle step belongs to the first evolution. -/
lemma join_first (e₁ : Evolution P₁ K₁ 2) (sh₁ : Steps P₁ (stepsOf K₁))
    (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B) (T : Test θ M L) (v : Fin m → ℝ)
    {s h t : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (h0 : 0 < h) (t0 : 0 < t) (ht : h + t ≤ 1) :
    ∫ z : Ω₁ × (Ω₁ × (Ω₂ × S)), θ (fun i => B z.2.2.2 (v i) - fullOutput (stepsOf K₁ t z.1)
        (fullOutput (stepsOf K₁ h z.2.1) (fullOutput (stepsOf K₂ s z.2.2.1) (B z.2.2.2))) 0)
        ∂P₁.prod (P₁.prod (P₂.prod Q)) = mixed P₁ K₁ P₂ K₂ Q B θ v s (h + t) := by
  have c := compose e₁ sh₁ h0 t0 ht ((Level.of_motion hB).step sh₂ s0 s1).1
    (motion_out_meas hB sh₂ s0 s1)
  have mF : Measurable fun w : (Ω₂ × S) × (ℝ → ℝ) => θ fun i => B w.1.2 (v i) - w.2 0 :=
    T.cont.measurable.comp (measurable_pi_iff.2 fun i => ((measurable_pi_apply (v i)).comp
      (hB.measurable.comp (measurable_snd.comp measurable_fst))).sub
        ((measurable_pi_apply 0).comp measurable_snd))
  exact (c.comp mF).integral_eq

omit [IsProbabilityMeasure P₁] in
/-- The middle step belongs to the second evolution. -/
lemma join_second (e₂ : Evolution P₂ K₂ 2) (sh₁ : Steps P₁ (stepsOf K₁))
    (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B) (T : Test θ M L) (v : Fin m → ℝ)
    {s h t : ℝ} (s0 : 0 < s) (h0 : 0 < h) (hs : s + h ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1) :
    ∫ z : Ω₁ × (Ω₂ × (Ω₂ × S)), θ (fun i => B z.2.2.2 (v i) - fullOutput (stepsOf K₁ t z.1)
        (fullOutput (stepsOf K₂ h z.2.1) (fullOutput (stepsOf K₂ s z.2.2.1) (B z.2.2.2))) 0)
        ∂P₁.prod (P₂.prod (P₂.prod Q)) = mixed P₁ K₁ P₂ K₂ Q B θ v (s + h) t := by
  have ev := (sh₁ S Q B hB).kernel
  have ck := ev.continuous t t0 t1
  have mk := ev.measurable t t0 t1
  have l0 := Level.of_motion hB
  have l1 := (l0.step sh₂ s0 (by linarith)).1
  have l2 := (l1.step sh₂ h0 (by linarith)).1
  have l3 := (l0.step sh₂ (add_pos s0 h0) hs).1
  have c := compose e₂ sh₂ s0 h0 hs l0 hB.measurable
  let F : Ω₁ × (S × (ℝ → ℝ)) → ℝ := fun w =>
    θ fun i => B w.2.1 (v i) - out (stepsOf K₁ t w.1) w.2.2 0
  have mF : Measurable F := T.cont.measurable.comp (measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply (v i)).comp (hB.measurable.comp (measurable_fst.comp
      measurable_snd))).sub ((measurable_pi_apply 0).comp (out_meas (mk.comp measurable_fst)
        (measurable_snd.comp measurable_snd))))
  let f : Ω₂ × (Ω₂ × S) → S × (ℝ → ℝ) := fun q => (q.2.2, fullOutput (stepsOf K₂ h q.1)
    (fullOutput (stepsOf K₂ s q.2.1) (B q.2.2)))
  let g : Ω₂ × S → S × (ℝ → ℝ) := fun p => (p.2, fullOutput (stepsOf K₂ (s + h) p.1) (B p.2))
  have af : AEMeasurable f (P₂.prod (P₂.prod Q)) := c.aemeasurable_fst
  have ag : AEMeasurable g (P₂.prod Q) := c.aemeasurable_snd
  have law : (P₁.prod (P₂.prod (P₂.prod Q))).map (Prod.map id f) =
      (P₁.prod (P₂.prod Q)).map (Prod.map id g) := by
    have a := Measure.map_prod_map_of_aemeasurable (μa := P₁) (μc := P₂.prod (P₂.prod Q))
      aemeasurable_id af
    have b := Measure.map_prod_map_of_aemeasurable (μa := P₁) (μc := P₂.prod Q)
      aemeasurable_id ag
    rw [← a, ← b, c.map_eq]
  have id₁ : IdentDistrib (Prod.map id f) (Prod.map id g) (P₁.prod (P₂.prod (P₂.prod Q)))
      (P₁.prod (P₂.prod Q)) :=
    ⟨measurable_fst.aemeasurable.prodMk af.comp_snd, measurable_fst.aemeasurable.prodMk ag.comp_snd,
      law⟩
  have r := (id₁.comp mF).integral_eq
  refine (integral_congr_ae ?_).trans (r.trans (integral_congr_ae ?_))
  · filter_upwards [ae_snd (P := P₁) l2.cont] with z hz
    simp only [Function.comp_apply, F, f, Prod.map, id]
    rw [full_eq_out (ck z.1) hz]
  · filter_upwards [ae_snd (P := P₁) l3.cont] with z hz
    simp only [Function.comp_apply, F, g, Prod.map, id]
    rw [full_eq_out (ck z.1) hz]

/-! ### Continuity in the shift -/

lemma test_cont (T : Test θ M L) {H : X → ℝ → ℝ} (mH : Measurable H) (cH : ∀ x, Continuous (H x))
    {A : X → ℝ} (mA : AEMeasurable A μ) (v : Fin m → ℝ) :
    Continuous fun δ : ℝ => ∫ x, θ (fun i => H x (v i + δ) - A x) ∂μ := by
  refine continuous_of_dominated (bound := fun _ => M) (fun δ => ?_) (fun δ => .of_forall fun x =>
    T.bound _) (integrable_const _) (.of_forall fun x => ?_)
  · exact (T.int (aemeasurable_pi_iff.2 fun i =>
      ((measurable_pi_apply (v i + δ)).comp mH).aemeasurable.sub mA)).1
  · exact T.cont.comp (continuous_pi fun i =>
      ((cH x).comp (continuous_const.add continuous_id)).sub continuous_const)

lemma mixed_cont (sh₁ : Steps P₁ (stepsOf K₁)) (sh₂ : Steps P₂ (stepsOf K₂))
    (hB : TwoSidedMotion Q B) (T : Test θ M L) (v : Fin m → ℝ) {s t : ℝ} (s0 : 0 < s)
    (s1 : s ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1) :
    Continuous fun δ : ℝ => mixed P₁ K₁ P₂ K₂ Q B θ (fun i => v i + δ) s t := by
  obtain ⟨C, -, cs⟩ := current_small sh₁
  have mR := motion_out_meas hB sh₂ s0 s1
  have i := (cs _ (P₂.prod Q) _ ((Level.of_motion hB).step sh₂ s0 s1).1 t t0 t1).1
  refine test_cont T (H := fun q : Ω₁ × (Ω₂ × S) => B q.2.2)
    (hB.measurable.comp (measurable_snd.comp measurable_snd)) (fun q => hB.continuous _) ?_ v
  refine (i.1.aemeasurable.add ((measurable_pi_apply 0).comp
    (mR.comp measurable_snd)).aemeasurable).congr (.of_forall fun q => ?_)
  simp

lemma single_cont {K : Ω → Field} (sh : Steps P (stepsOf K)) (hB : TwoSidedMotion Q B)
    (T : Test θ M L) (v : Fin m → ℝ) :
    Continuous fun δ : ℝ => single P K Q B θ (fun i => v i + δ) 1 :=
  test_cont T (H := fun q : Ω × S => B q.2) (hB.measurable.comp measurable_snd)
    (fun _ => hB.continuous _) ((measurable_pi_apply 0).comp
      (motion_out_meas hB sh one_pos le_rfl)).aemeasurable v

lemma shift_mem (j : ℕ) : ∀ᵐ δ ∂shiftLaw j, δ ∈ Icc (0 : ℝ) (1 / j) :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

lemma shift_int (j : ℕ) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (shiftLaw j) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).smul_measure (by simp)

lemma shift_close {j : ℕ} (hj : 1 ≤ j) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {e : ℝ} (h : ∀ δ ∈ Icc (0 : ℝ) (1 / j), |f δ - g δ| ≤ e) :
    |∫ δ, f δ ∂shiftLaw j - ∫ δ, g δ ∂shiftLaw j| ≤ e := by
  have := shiftLaw_prob hj
  rw [← integral_sub (shift_int j hf) (shift_int j hg)]
  have a := norm_integral_le_of_norm_le_const (μ := shiftLaw j) (f := fun δ => f δ - g δ) (C := e)
    (by filter_upwards [shift_mem j] with δ hδ using h δ hδ)
  simpa using a

/-- A continuous function with average zero on every interval [0,1/j] is zero at zero. -/
lemma zero_of_average {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ j : ℕ, 1 ≤ j → ∫ δ, f δ ∂shiftLaw j = 0) : f 0 = 0 := by
  by_contra n
  have c : 0 < |f 0| / 2 := by have := abs_pos.2 n; linarith
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.continuous_iff.1 hf 0 _ c
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt ρ0
  have k : |∫ δ, f δ ∂shiftLaw (j + 1) - ∫ _, f 0 ∂shiftLaw (j + 1)| ≤ |f 0| / 2 := by
    refine shift_close (by omega) hf continuous_const fun δ hδ => (hρ δ ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    refine hδ.2.trans_lt ?_
    push_cast
    exact hj
  have := shiftLaw_prob (j := j + 1) (by omega)
  rw [h _ (by omega), integral_const, probReal_univ, one_smul, zero_sub, abs_neg] at k
  linarith

/-! ### The sum of the errors -/

/-- The error of one step is smaller than the step. -/
lemma error_small (C : ℝ) : Tendsto (fun h : ℝ => C * h ^ (1 / 10 : ℝ) * (1 + |Real.log h|) ^ C)
    (𝓝[>] 0) (𝓝 0) := by
  let D := max C 0
  have D0 : 0 ≤ D := le_max_right _ _
  have o := isLittleO_abs_log_rpow_rpow_nhdsGT_zero (s := -(1 / 10)) D (by norm_num)
  have t : Tendsto (fun h : ℝ => |C| * 2 ^ D * (|Real.log h| ^ D / h ^ (-(1 / 10) : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by simpa using o.tendsto_div_nhds_zero.const_mul (|C| * 2 ^ D)
  refine squeeze_zero_norm' ?_ t
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, h < Real.exp (-1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos _))
  filter_upwards [small, self_mem_nhdsWithin] with h h1 h0
  have h0' : 0 < h := h0
  have l : Real.log h ≤ -1 := by
    have := Real.log_le_log h0' h1.le
    rwa [Real.log_exp] at this
  have a1 : 1 ≤ |Real.log h| := by rw [abs_of_nonpos (by linarith)]; linarith
  have p : (1 + |Real.log h|) ^ C ≤ 2 ^ D * |Real.log h| ^ D := by
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) D0)
  have q : 0 ≤ (1 + |Real.log h|) ^ C := by positivity
  have r : 0 < h ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos h0' _
  rw [Real.rpow_neg h0'.le, div_inv_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos r,
    abs_of_nonneg q]
  calc |C| * h ^ (1 / 10 : ℝ) * (1 + |Real.log h|) ^ C
      ≤ |C| * h ^ (1 / 10 : ℝ) * (2 ^ D * |Real.log h| ^ D) := by gcongr
    _ = _ := by ring

/-- **The telescope.** A function whose change over a short time h is at most
C h^(11/10) (1 + |log h|)^C is constant. -/
lemma constant_of_steps {J : ℝ → ℝ} {C h₀ a b : ℝ} (hh : 0 < h₀)
    (st : ∀ h s : ℝ, 0 < h → h ≤ h₀ → a ≤ s → s ≤ b - h →
      |J s - J (s + h)| ≤ C * h ^ (11 / 10 : ℝ) * (1 + |Real.log h|) ^ C) (hab : a < b) :
    J a = J b := by
  have d0 : 0 < b - a := sub_pos.2 hab
  have t0 : Tendsto (fun n : ℕ => (b - a) / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos d0 this
  have t := ((error_small C).comp t0).const_mul (b - a)
  rw [mul_zero] at t
  have key : ∀ᶠ n : ℕ in atTop, |J a - J b| ≤ (b - a) * ((fun h : ℝ => C * h ^ (1 / 10 : ℝ) *
      (1 + |Real.log h|) ^ C) ∘ fun n : ℕ => (b - a) / (n : ℝ)) n := by
    have s0 : ∀ᶠ n : ℕ in atTop, (b - a) / (n : ℝ) ≤ h₀ :=
      (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const hh
    filter_upwards [s0, eventually_gt_atTop 0] with n h1 hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    set h := (b - a) / (n : ℝ) with hdef
    have hpos : 0 < h := div_pos d0 n0
    have nh : n * h = b - a := by rw [hdef]; field_simp
    set r := C * h ^ (11 / 10 : ℝ) * (1 + |Real.log h|) ^ C
    have ind : ∀ i : ℕ, i ≤ n → |J a - J (a + i * h)| ≤ i * r := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have ih := ih (by omega)
        have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        have s := st h (a + i * h) hpos h1 (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
          (by nlinarith)
        have e : a + i * h + h = a + ((i + 1 : ℕ) : ℝ) * h := by push_cast; ring
        rw [e] at s
        have := abs_sub_le (J a) (J (a + i * h)) (J (a + ((i + 1 : ℕ) : ℝ) * h))
        push_cast at *
        linarith
    have fin := ind n le_rfl
    rw [nh, show a + (b - a) = b by ring] at fin
    refine fin.trans_eq ?_
    have p : h ^ (11 / 10 : ℝ) = h * h ^ (1 / 10 : ℝ) := by
      rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.rpow_add hpos, Real.rpow_one]
    simp only [Function.comp_apply, r]
    rw [p]
    calc (n : ℝ) * (C * (h * h ^ (1 / 10 : ℝ)) * (1 + |Real.log h|) ^ C)
        = n * h * (C * h ^ (1 / 10 : ℝ) * (1 + |Real.log h|) ^ C) := by ring
      _ = _ := by rw [nh]
  have z := ge_of_tendsto t key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 z)

/-! ### The same tests at time one -/

/-- **Equal tests.** From a Brownian profile, both evolutions give the same joint tests of the
profile at rational sites and the output at zero at time one. -/
theorem singles_eq (e₁ : Evolution P₁ K₁ 2) (e₂ : Evolution P₂ K₂ 2)
    (sh₁ : Steps P₁ (stepsOf K₁)) (sh₂ : Steps P₂ (stepsOf K₂)) (hB : TwoSidedMotion Q B)
    (pr : ReversiblePair P₂ (stepsOf K₂) Q B)
    (cr : ConfinedMaxima P₂ (transposed (stepsOf K₂)) Q fun σ x => -B σ x)
    (sc : StepComparison P₁ (stepsOf K₁) P₂ (stepsOf K₂) Q B) (hm : 1 ≤ m)
    (hψ : ∃ L : ℝ≥0, LipschitzWith L ψ) (cψ : HasCompactSupport ψ)
    (hφ : ∃ L : ℝ≥0, LipschitzWith L φ) (cφ : HasCompactSupport φ) (x : Fin m → ℚ) :
    single P₁ K₁ Q B (overLevel φ ψ) (fun i => (x i : ℝ)) 1 =
      single P₂ K₂ Q B (overLevel φ ψ) (fun i => (x i : ℝ)) 1 := by
  obtain ⟨M, L, T⟩ := overLevel_test hψ cψ hφ cφ
  set θ := overLevel φ ψ
  let v : Fin m → ℝ := fun i => x i
  have c₁ := single_cont sh₁ hB T v
  have c₂ := single_cont sh₂ hB T v
  suffices H : ∀ j : ℕ, 1 ≤ j →
      ∫ δ, single P₁ K₁ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j =
        ∫ δ, single P₂ K₂ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j by
    have z := zero_of_average (c₁.sub c₂) fun j hj => by
      have := integral_sub (shift_int j c₁) (shift_int j c₂)
      rw [H j hj, sub_self] at this
      exact this
    simpa [v, sub_eq_zero] using z
  intro j hj
  let J : ℝ → ℝ := fun s =>
    ∫ δ, mixed P₁ K₁ P₂ K₂ Q B θ (fun i => v i + δ) s (1 - s) ∂shiftLaw j
  -- the pairing is constant in the time of the change
  have const (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε < 1 / 2) : J ε = J (1 - ε) := by
    obtain ⟨C, h₀, hh, st⟩ := sc ψ m φ x j ε hm hj ε0 ε1 hψ cψ hφ cφ
    refine constant_of_steps (C := C) (h₀ := h₀) hh (fun h s h0 h1 hs hs' => ?_) (by linarith)
    obtain ⟨i₁, i₂, b⟩ := st h s h0 h1 hs hs'
    rw [pairing_eq hB sh₁ sh₁ sh₂ (by linarith) (by linarith) h0 (by linarith) (by linarith)
        (by linarith) x hj i₁,
      pairing_eq hB sh₁ sh₂ sh₂ (by linarith) (by linarith) h0 (by linarith) (by linarith)
        (by linarith) x hj i₂] at b
    have a₁ (δ : ℝ) := join_first e₁ sh₁ sh₂ hB T (fun i => v i + δ) (s := s) (h := h)
      (t := 1 - s - h) (by linarith) (by linarith) h0 (by linarith) (by linarith)
    have a₂ (δ : ℝ) := join_second e₂ sh₁ sh₂ hB T (fun i => v i + δ) (s := s) (h := h)
      (t := 1 - s - h) (by linarith) h0 (by linarith) (by linarith) (by linarith)
    simp only [v, show h + (1 - s - h) = 1 - s by ring] at a₁
    simp only [v, show 1 - s - h = 1 - (s + h) by ring] at a₂ b
    simp only [show 1 - (s + h) = 1 - s - h by ring] at a₁ a₂ b
    simp only [θ] at a₁ a₂
    simp only [a₁, a₂] at b
    simpa only [J, v, θ, show 1 - (s + h) = 1 - s - h by ring] using b
  -- the two ends
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => ?_))
  have M0 := T.pos
  have L0 := T.nonneg
  let c := L + 2 * M * m + 2
  have c0 : 0 < c := by positivity
  obtain ⟨s₀, a0, a1, early⟩ := early_end e₁ sh₁ sh₂ hB pr cr T (η := η / c) (by positivity)
  obtain ⟨C, hC, late⟩ := late_end (K₁ := K₁) (P₁ := P₁) e₂ sh₁ sh₂ hB T
  obtain ⟨ε, ε0, ε1, ε2, ε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ε ≤ s₀ ∧
      C * ε ^ (1 / 3 : ℝ) ≤ η / c := by
    refine ⟨min (min (1 / 4) s₀) ((η / c / C) ^ (3 : ℝ)), by positivity,
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have := Real.rpow_le_rpow (z := 1 / 3) (by positivity)
      (min_le_right (min (1 / 4) s₀) ((η / c / C) ^ (3 : ℝ))) (by norm_num)
    rw [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one, le_div_iff₀ hC] at this
    linarith
  have b₁ := shift_close hj (mixed_cont sh₁ sh₂ hB T v ε0 (by linarith)
    (show 0 < 1 - ε by linarith) (by linarith)) c₁ fun δ _ => early (fun i => v i + δ) ε ε0 ε2
  have b₂ := shift_close hj (mixed_cont sh₁ sh₂ hB T v (show 0 < 1 - ε by linarith)
    (by linarith) (show 0 < 1 - (1 - ε) by linarith) (by linarith)) c₂ fun δ _ =>
      late (fun i => v i + δ) (1 - ε) (by linarith) (by linarith)
  rw [show 1 - (1 - ε) = ε by ring] at b₂
  have k := const ε ε0 ε1
  simp only [J, show 1 - (1 - ε) = ε by ring] at k
  rw [k] at b₁
  have tot : (L + 2 * M * m) * (η / c) + η / c + η / c = η := by
    rw [show (L + 2 * M * m) * (η / c) + η / c + η / c = c * (η / c) by simp only [c]; ring]
    field_simp
  have z := abs_sub_le (∫ δ, single P₁ K₁ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j)
    (∫ δ, mixed P₁ K₁ P₂ K₂ Q B θ (fun i => v i + δ) (1 - ε) ε ∂shiftLaw j)
    (∫ δ, single P₂ K₂ Q B θ (fun i => v i + δ) 1 ∂shiftLaw j)
  rw [abs_sub_comm] at b₁
  linarith

end TetrominoDeposition.Goe.Equal
