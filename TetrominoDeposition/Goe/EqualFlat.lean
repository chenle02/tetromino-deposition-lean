/-
Le Chen. T:goe-flat, unit U8, last part: from Brownian profiles to the flat profile, and the
proof of `FlatTransfer.EqualAtOne`. The tests of the profile are localized, at more and more
rational sites, to profiles H with |H(x)| ≤ 2ρ(1+x²). These have positive mass (small values
of Brownian motion), and by the quadratic strip the output at zero from such a profile is
close to the output from the flat one. So the two flat outputs have the same tests, hence the
same law. Hypotheses of the closing theorem: `StepTarget` (L:goe-step) and `StepSupply` (from
unit U6). Book, Chapter 18, where the difference is shown to vanish almost everywhere first.
-/
module

public import TetrominoDeposition.Goe.EqualTelescope
public import TetrominoDeposition.Goe.StepSupplyTarget
public import TetrominoDeposition.Goe.FlatFromReferenceLinks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Equal

/-! ### Small profiles give almost the flat output -/

/-- A kernel below a parabola does not see a small profile. -/
lemma small_profile {f H : ℝ → ℝ} {c N ρ : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (h2 : ρ ≤ c / 2) (up : ∀ x, f x ≤ N - c * x ^ 2) (low : -N ≤ f 0)
    (hH : ∀ x, |H x| ≤ ρ * (1 + x ^ 2)) :
    |(⨆ x, H x + f x) - ⨆ x, f x| ≤ ρ * (1 + 2 / c * (2 * N + 2)) := by
  set r := 2 / c * (2 * N + 2) with hr
  have r0 : 0 ≤ r := by positivity
  have cr : c / 2 * r = 2 * N + 2 := by rw [hr]; field_simp
  have b1 (x : ℝ) : H x + f x ≤ N + 1 - c / 2 * x ^ 2 := by
    have a := (abs_le.1 (hH x)).2
    have := up x
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  have b2 (x : ℝ) : f x ≤ N - c / 2 * x ^ 2 := by
    have := up x
    nlinarith [sq_nonneg x]
  have bd1 : BddAbove (range fun x => H x + f x) :=
    ⟨N + 1, by rintro _ ⟨x, rfl⟩; have := b1 x; nlinarith [sq_nonneg x]⟩
  have bd2 : BddAbove (range f) :=
    ⟨N, by rintro _ ⟨x, rfl⟩; have := b2 x; nlinarith [sq_nonneg x]⟩
  have H0 := (abs_le.1 (hH 0))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_one] at H0
  have e0 : 0 ≤ ρ * (1 + r) := by positivity
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun x => ?_
    by_cases hx : x ^ 2 ≤ r
    · have a := (abs_le.1 (hH x)).2
      have b := le_ciSup bd2 x
      nlinarith [mul_le_mul_of_nonneg_left hx h0]
    · have b := le_ciSup bd2 0
      have := b1 x
      nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hx).le (half_pos hc).le]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun x => ?_
    by_cases hx : x ^ 2 ≤ r
    · have a := (abs_le.1 (hH x)).1
      have b := le_ciSup bd1 x
      nlinarith [mul_le_mul_of_nonneg_left hx h0]
    · have b := le_ciSup bd1 0
      have := b2 x
      nlinarith [mul_le_mul_of_nonneg_left (not_le.1 hx).le (half_pos hc).le]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

omit [IsProbabilityMeasure P] in
/-- The output at zero is close to the flat one, in probability, for all small profiles. -/
lemma near_flat (st : QuadraticStrip P (stepsOf K)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ H : ℝ → ℝ, (∀ x, |H x| ≤ ρ * (1 + x ^ 2)) →
      P.real {ω | η < |fullOutput (stepsOf K 1 ω) H 0 -
        fullOutput (stepsOf K 1 ω) (fun _ => 0) 0|} ≤ η := by
  obtain ⟨c, C, n, hc, hC, h⟩ := st
  obtain ⟨u, h1, h2⟩ : ∃ u : ℝ, 1 ≤ u ∧ C * Real.exp (-u) ≤ η := by
    have t : Tendsto (fun ξ : ℝ => C * Real.exp (-ξ)) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    rw [mul_zero] at t
    obtain ⟨ξ, a, b⟩ := ((eventually_ge_atTop (1 : ℝ)).and (t.eventually_le_const hη)).exists
    exact ⟨ξ, a, b⟩
  have u0 : 0 < u := by linarith
  set N := C * u ^ n with hN
  have N0 : 0 ≤ N := by positivity
  set w := 1 + 2 / c * (2 * N + 2)
  have w0 : 0 < w := by positivity
  refine ⟨min (min 1 (c / 2)) (η / w), by positivity, fun H hH => ?_⟩
  set ρ := min (min 1 (c / 2)) (η / w)
  have ρ0 : 0 ≤ ρ := by positivity
  have ρw : ρ * w ≤ η := by
    have : ρ ≤ η / w := min_le_right _ _
    rwa [le_div_iff₀ w0] at this
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hη.le (((measure_mono ?_).trans
    (h 1 0 u one_pos h1)).trans (ENNReal.ofReal_le_ofReal h2))
  intro ω hω all
  have a := all 0 (by simp)
  simp only [Real.one_rpow, mul_one, div_one, zero_sub, even_two, Even.neg_pow] at a
  have b := small_profile (f := fun x => stepsOf K 1 ω x 0) (H := H) hc N0 ρ0
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (fun x => by have := (a x).2; linarith) (by have := (a 0).1; simp at this; linarith) hH
  have e : fullOutput (stepsOf K 1 ω) (fun _ => 0) 0 = ⨆ x, stepsOf K 1 ω x 0 :=
    iSup_congr fun x => zero_add _
  simp only [mem_ofPred_eq] at hω
  rw [e] at hω
  exact absurd (b.trans ρw) (not_le.2 hω)

/-! ### The localizing tests -/

/-- The weight at a site. -/
def width (ρ : ℝ) (x : ℝ) : ℝ := ρ * (1 + x ^ 2)

/-- One when all coordinates are within the widths, zero when one is beyond twice its width. -/
def window {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  max 0 (min 1 (2 - ‖fun i => v i / w i‖))

lemma window_nonneg {n : ℕ} (w v : Fin n → ℝ) : 0 ≤ window w v := le_max_left _ _

lemma window_le {n : ℕ} (w v : Fin n → ℝ) : window w v ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma window_one {n : ℕ} {w v : Fin n → ℝ} (hw : ∀ i, 0 < w i) (h : ∀ i, |v i| ≤ w i) :
    window w v = 1 := by
  have : ‖fun i => v i / w i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw i), div_le_one (hw i)]
    exact h i
  rw [window, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma window_support {n : ℕ} {w v : Fin n → ℝ} (hw : ∀ i, 0 < w i) (h : window w v ≠ 0)
    (i : Fin n) : |v i| ≤ 2 * w i := by
  by_contra hi
  refine h (max_eq_left ((min_le_right _ _).trans ?_))
  have a := norm_le_pi_norm (fun i => v i / w i) i
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw i), div_le_iff₀ (hw i)] at a
  have b : 2 * w i < ‖fun i => v i / w i‖ * w i := (not_le.1 hi).trans_le a
  have := lt_of_mul_lt_mul_right b (hw i).le
  linarith

lemma window_lip {n : ℕ} {w : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ∀ i, ρ ≤ w i) :
    ∃ L : ℝ≥0, LipschitzWith L (window w) := by
  have i0 : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ).le
  refine ⟨⟨ρ⁻¹, i0⟩, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
  have clip (a b : ℝ) : |max 0 (min 1 (2 - a)) - max 0 (min 1 (2 - b))| ≤ |a - b| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [show 2 - a - (2 - b) = -(a - b) by ring, abs_neg]
  rw [Real.dist_eq, dist_eq_norm]
  refine (clip _ _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg i0 (norm_nonneg _))).2 fun i => ?_
  simp only [Pi.sub_apply, ← sub_div]
  have wi := hρ.trans_le (hw i)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos wi, div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hρ (hw i)) (norm_le_pi_norm (v - v') i) (abs_nonneg _) i0

lemma window_compact {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    HasCompactSupport (window w) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin n → ℝ) (2 * ∑ i, w i)) fun v hv => ?_
  rw [mem_closedBall_zero_iff]
  have s0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hw i).le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have a := window_support hw hv i
  have b := Finset.single_le_sum (f := w) (fun i _ => (hw i).le) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  linarith

/-- The rational sites in a sequence that starts at zero. -/
def site (n : ℕ) : ℚ := Nat.casesOn n 0 fun n => (exists_surjective_nat ℚ).choose n

lemma site_surj (q : ℚ) : ∃ n, site n = q := by
  obtain ⟨n, hn⟩ := (exists_surjective_nat ℚ).choose_spec q
  exact ⟨n + 1, hn⟩

/-- The window at the first n + 1 sites. -/
def look (ρ : ℝ) (n : ℕ) (H : ℝ → ℝ) : ℝ :=
  window (fun i : Fin (n + 1) => width ρ (site i)) fun i => H (site i)

/-- The windows at all sites. -/
def lookAll (ρ : ℝ) (H : ℝ → ℝ) : ℝ := ⨅ n, look ρ n H

lemma width_pos {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : 0 < width ρ x := by unfold width; positivity

lemma look_anti (ρ : ℝ) (H : ℝ → ℝ) : Antitone fun n => look ρ n H := by
  intro n k h
  refine max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left ?_ 2))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact norm_le_pi_norm (fun i : Fin (k + 1) => H (site i) / width ρ (site i))
    ⟨i, by have := i.2; omega⟩

lemma look_bdd (ρ : ℝ) (H : ℝ → ℝ) : BddBelow (range fun n => look ρ n H) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact window_nonneg _ _⟩

lemma look_tendsto (ρ : ℝ) (H : ℝ → ℝ) :
    Tendsto (fun n => look ρ n H) atTop (𝓝 (lookAll ρ H)) :=
  tendsto_atTop_ciInf (look_anti ρ H) (look_bdd ρ H)

lemma lookAll_nonneg (ρ : ℝ) (H : ℝ → ℝ) : 0 ≤ lookAll ρ H :=
  le_ciInf fun _ => window_nonneg _ _

lemma lookAll_le (ρ : ℝ) (H : ℝ → ℝ) (n : ℕ) : lookAll ρ H ≤ look ρ n H :=
  ciInf_le (look_bdd ρ H) n

lemma lookAll_one {ρ : ℝ} (hρ : 0 < ρ) {H : ℝ → ℝ} (h : ∀ x, |H x| ≤ width ρ x) :
    lookAll ρ H = 1 := by
  have (n : ℕ) : look ρ n H = 1 := window_one (fun i => width_pos hρ _) fun i => h _
  simp [lookAll, this]

lemma lookAll_small {ρ : ℝ} (hρ : 0 < ρ) {H : ℝ → ℝ} (cH : Continuous H)
    (h : lookAll ρ H ≠ 0) (x : ℝ) : |H x| ≤ 2 * ρ * (1 + x ^ 2) := by
  have c : IsClosed {x : ℝ | |H x| ≤ 2 * ρ * (1 + x ^ 2)} :=
    isClosed_le cH.abs (by fun_prop)
  refine c.closure_subset_iff.2 ?_ ((Rat.denseRange_cast (𝕜 := ℝ)) x)
  rintro _ ⟨q, rfl⟩
  obtain ⟨n, hn⟩ := site_surj q
  have p : look ρ n H ≠ 0 := fun e => h (le_antisymm (e ▸ lookAll_le ρ H n) (lookAll_nonneg ρ H))
  have := window_support (fun i => width_pos hρ _) p (Fin.last n)
  simp only [Fin.val_last, hn, width] at this
  simp only [mem_ofPred_eq]
  linarith

lemma look_meas {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : Measurable (look ρ n) := by
  obtain ⟨L, hL⟩ := window_lip (w := fun i : Fin (n + 1) => width ρ (site i)) hρ fun i => by
    unfold width; nlinarith [sq_nonneg ((site i : ℚ) : ℝ)]
  exact hL.continuous.measurable.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)

lemma lookAll_meas {ρ : ℝ} (hρ : 0 < ρ) : Measurable (lookAll ρ) :=
  Measurable.iInf fun n => look_meas hρ n

/-! ### The localized tests -/

variable {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q] {B : S → ℝ → ℝ}
  {ψ : ℝ → ℝ} {M : ℝ}

/-- The profile with its level. -/
def lift (B : S → ℝ → ℝ) (y : S × ℝ) : ℝ → ℝ := fun x => B y.1 x + y.2

omit [IsProbabilityMeasure Q] in
lemma lift_meas (hB : TwoSidedMotion Q B) : Measurable (lift B) :=
  measurable_pi_iff.2 fun x =>
    ((measurable_pi_apply x).comp (hB.measurable.comp measurable_fst)).add measurable_snd

omit [IsProbabilityMeasure Q] in
/-- The level of a localized profile is small, since the first site is zero. -/
lemma look_level (hB : TwoSidedMotion Q B) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (y : S × ℝ) :
    look ρ n (lift B y) ≤ (Icc (-(2 * ρ)) (2 * ρ)).indicator (fun _ => (1 : ℝ)) y.2 := by
  by_cases h : y.2 ∈ Icc (-(2 * ρ)) (2 * ρ)
  · rw [indicator_of_mem h]
    exact window_le _ _
  · rw [indicator_of_notMem h]
    refine le_of_eq (by_contra fun e => h ?_)
    have a := window_support (fun i => width_pos hρ _) e 0
    have z : ((site ((0 : Fin (n + 1)) : ℕ) : ℚ) : ℝ) = 0 := by simp [site]
    simp only [z, lift, hB.pinned, zero_add, width] at a
    norm_num at a
    exact ⟨by linarith [(abs_le.1 a).1], by linarith [(abs_le.1 a).2]⟩

lemma level_int (ρ : ℝ) {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable (fun y : X × ℝ => (Icc (-(2 * ρ)) (2 * ρ)).indicator (fun _ => (1 : ℝ)) y.2)
      (μ.prod volume) := by
  have i : Integrable ((Icc (-(2 * ρ)) (2 * ρ)).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  exact i.comp_snd μ

/-- The mass of the localized profiles. -/
def mass (Q : Measure S) (B : S → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ y : S × ℝ, lookAll ρ (lift B y) ∂Q.prod volume

lemma mass_int (hB : TwoSidedMotion Q B) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun y : S × ℝ => lookAll ρ (lift B y)) (Q.prod volume) := by
  refine (level_int ρ Q).mono' ((lookAll_meas hρ).comp (lift_meas hB)).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lookAll_nonneg _ _)]
  exact (lookAll_le _ _ 0).trans (look_level hB hρ 0 y)

lemma mass_pos (hB : TwoSidedMotion Q B) {ρ : ℝ} (hρ : 0 < ρ) : 0 < mass Q B ρ := by
  rw [mass, integral_pos_iff_support_of_nonneg (fun y => lookAll_nonneg _ _) (mass_int hB hρ)]
  have small := Line.lineSmall S Q 2 B (twoSidedMotion_iff.1 hB) (ρ / 2) (by positivity)
  have v : (0 : ℝ≥0∞) < volume (Icc (-(ρ / 2)) (ρ / 2)) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    linarith
  have p : 0 < (Q.prod volume) ({σ | ∀ x : ℝ, |B σ x| ≤ ρ / 2 * (1 + x ^ 2)} ×ˢ
      Icc (-(ρ / 2)) (ρ / 2)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos small.ne' v.ne'
  refine p.trans_le (measure_mono ?_)
  rintro ⟨σ, ζ⟩ ⟨h1, h2⟩
  rw [mem_support, lookAll_one hρ fun x => ?_]
  · exact one_ne_zero
  · have a := h1 x
    have b := abs_le.2 h2
    have := abs_add_le (B σ x) ζ
    simp only [lift, width]
    simp only at b
    nlinarith [mul_nonneg hρ.le (sq_nonneg x)]

/-- The tests at the first sites have the localized test as their limit. -/
lemma single_tendsto (sh : Steps P (stepsOf K)) (hB : TwoSidedMotion Q B) {ρ : ℝ} (hρ : 0 < ρ)
    (cψ : Continuous ψ) (hM : ∀ z, |ψ z| ≤ M) :
    Tendsto (fun n : ℕ => single P K Q B
        (overLevel (window fun i : Fin (n + 1) => width ρ (site i)) ψ)
        (fun i => (site i : ℝ)) 1) atTop
      (𝓝 (∫ z : (Ω × S) × ℝ, lookAll ρ (lift B (z.1.2, z.2)) *
        ψ (fullOutput (stepsOf K 1 z.1.1) (B z.1.2) 0 + z.2) ∂(P.prod Q).prod volume)) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have mA : Measurable fun p : Ω × S => fullOutput (stepsOf K 1 p.1) (B p.2) 0 :=
    (measurable_pi_apply 0).comp (motion_out_meas hB sh one_pos le_rfl)
  have mψ : Measurable fun z : (Ω × S) × ℝ =>
      ψ (fullOutput (stepsOf K 1 z.1.1) (B z.1.2) 0 + z.2) :=
    cψ.measurable.comp ((mA.comp measurable_fst).add measurable_snd)
  have ml : Measurable fun z : (Ω × S) × ℝ => lift B (z.1.2, z.2) :=
    (lift_meas hB).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let G : ℕ → (Ω × S) × ℝ → ℝ := fun n z => look ρ n (lift B (z.1.2, z.2)) *
    ψ (fullOutput (stepsOf K 1 z.1.1) (B z.1.2) 0 + z.2)
  have mG (n : ℕ) : AEStronglyMeasurable (G n) ((P.prod Q).prod volume) :=
    (((look_meas hρ n).comp ml).mul mψ).aestronglyMeasurable
  have bG (n : ℕ) : ∀ᵐ z ∂(P.prod Q).prod volume, ‖G n z‖ ≤
      (Icc (-(2 * ρ)) (2 * ρ)).indicator (fun _ => (1 : ℝ)) z.2 * M := by
    refine .of_forall fun z => ?_
    have l0 : 0 ≤ look ρ n (lift B (z.1.2, z.2)) := window_nonneg _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg l0]
    exact mul_le_mul (look_level hB hρ n (z.1.2, z.2)) (hM _) (abs_nonneg _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  have iD := (level_int ρ (P.prod Q)).mul_const M
  have t := tendsto_integral_of_dominated_convergence _ mG iD bG
    (.of_forall fun z => (look_tendsto ρ (lift B (z.1.2, z.2))).mul_const _)
  refine t.congr fun n => ?_
  rw [integral_prod _ (iD.mono' (mG n) (bG n)), single]
  refine integral_congr_ae (.of_forall fun p => ?_)
  exact overLevel_eq (φ := window fun i : Fin (n + 1) => width ρ (site i))
    (ψ := ψ) (fun i => B p.2 (site i)) (fullOutput (stepsOf K 1 p.1) (B p.2) 0)

/-- **The localized test is the mass times the flat test**, up to a small multiple of the mass. -/
lemma localized (sh : Steps P (stepsOf K)) (hB : TwoSidedMotion Q B) {ρ e : ℝ} (hρ : 0 < ρ)
    (cψ : Continuous ψ) (hM : ∀ z, |ψ z| ≤ M)
    (near : ∀ H : ℝ → ℝ, Continuous H → (∀ x, |H x| ≤ 2 * ρ * (1 + x ^ 2)) →
      |∫ ω, ψ (fullOutput (stepsOf K 1 ω) H 0) ∂P -
        ∫ ω, ψ (fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) ∂P| ≤ e) :
    |∫ z : (Ω × S) × ℝ, lookAll ρ (lift B (z.1.2, z.2)) *
        ψ (fullOutput (stepsOf K 1 z.1.1) (B z.1.2) 0 + z.2) ∂(P.prod Q).prod volume -
      mass Q B ρ * ∫ ω, ψ (fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) ∂P| ≤ e * mass Q B ρ := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have ker := (sh S Q B hB).kernel
  have ck := ker.continuous 1 one_pos le_rfl
  have cl (y : S × ℝ) : Continuous (lift B y) := (hB.continuous y.1).add continuous_const
  let F : Ω × (S × ℝ) → ℝ := fun z => lookAll ρ (lift B z.2) *
    ψ (fullOutput (stepsOf K 1 z.1) (lift B z.2) 0)
  have mo : Measurable fun z : Ω × (S × ℝ) => fullOutput (stepsOf K 1 z.1) (lift B z.2) 0 := by
    have e : (fun z : Ω × (S × ℝ) => fullOutput (stepsOf K 1 z.1) (lift B z.2) 0) =
        fun z => out (stepsOf K 1 z.1) (lift B z.2) 0 :=
      funext fun z => full_eq_out (ck z.1) (cl z.2) 0
    rw [e]
    exact (measurable_pi_apply 0).comp (out_meas ((ker.measurable 1 one_pos le_rfl).comp
      measurable_fst) ((lift_meas hB).comp measurable_snd))
  have mF : Measurable F := ((lookAll_meas hρ).comp ((lift_meas hB).comp measurable_snd)).mul
    (cψ.measurable.comp mo)
  have iW := mass_int hB hρ
  have iF : Integrable F (P.prod (Q.prod volume)) := by
    refine ((iW.comp_snd P).mul_const M).mono' mF.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lookAll_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (lookAll_nonneg _ _)
  have mp := measurePreserving_prodAssoc P Q (volume : Measure ℝ)
  have s1 : ∫ z : (Ω × S) × ℝ, lookAll ρ (lift B (z.1.2, z.2)) *
      ψ (fullOutput (stepsOf K 1 z.1.1) (B z.1.2) 0 + z.2) ∂(P.prod Q).prod volume =
      ∫ z, F z ∂P.prod (Q.prod volume) := by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mF.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ((Level.of_motion hB).add sh one_pos le_rfl)] with z hz
    have := congrFun (hz z.2) 0
    simp only [F, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
    rw [← this]
    rfl
  have iI := iF.integral_prod_right
  rw [s1, integral_prod_symm _ iF, mass, ← integral_mul_const, ← integral_sub iI
    (iW.mul_const _), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (iI.sub (iW.mul_const _)).abs
    (iW.const_mul e) fun y => ?_)
  simp only [F, integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (lookAll_nonneg _ _)]
  by_cases h : lookAll ρ (lift B y) = 0
  · simp [h]
  · rw [mul_comm e]
    exact mul_le_mul_of_nonneg_left (near _ (cl y) (lookAll_small hρ (cl y) h))
      (lookAll_nonneg _ _)

/-! ### Laws on the line -/

/-- A tent over an open interval. -/
def tent (a b : ℝ) (n : ℕ) (z : ℝ) : ℝ := max 0 (min 1 (n * min (z - a) (b - z)))

lemma tent_lip (a b : ℝ) (n : ℕ) : LipschitzWith n (tent a b n) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [Real.dist_eq, Real.dist_eq]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show z - a - (z' - a) = z - z' by ring]
  · rw [show b - z - (b - z') = -(z - z') by ring, abs_neg]

lemma tent_out {a b : ℝ} {n : ℕ} {z : ℝ} (h : z ∉ Ioo a b) : tent a b n z = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ?_
  by_contra c
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (not_le.1 c)
  exact h ⟨by linarith, by linarith⟩

lemma tent_compact (a b : ℝ) (n : ℕ) : HasCompactSupport (tent a b n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) fun _ hz =>
    Ioo_subset_Icc_self (by_contra fun h => hz (tent_out h))

lemma tent_tendsto (a b z : ℝ) :
    Tendsto (fun n => tent a b n z) atTop (𝓝 ((Ioo a b).indicator (fun _ => (1 : ℝ)) z)) := by
  by_cases h : z ∈ Ioo a b
  · rw [indicator_of_mem h]
    have c : 0 < min (z - a) (b - z) := lt_min (sub_pos.2 h.1) (sub_pos.2 h.2)
    obtain ⟨n₀, hn⟩ := exists_nat_ge (1 / min (z - a) (b - z))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n h'
    have a1 : 1 ≤ (n : ℝ) * min (z - a) (b - z) := by
      rw [← div_le_iff₀ c]
      exact hn.trans (by exact_mod_cast h')
    rw [tent, min_eq_left a1, max_eq_right zero_le_one]
  · rw [indicator_of_notMem h]
    simp only [tent_out h]
    exact tendsto_const_nhds

/-- Lipschitz tests with compact support determine a law on the line. -/
lemma law_of_tests {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ ψ : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L ψ) → HasCompactSupport ψ →
      ∫ z, ψ z ∂μ = ∫ z, ψ z ∂ν) : μ = ν := by
  refine Real.measure_ext_Ioo_rat fun a b => ?_
  have lim (κ : Measure ℝ) [IsProbabilityMeasure κ] :
      Tendsto (fun n => ∫ z, tent a b n z ∂κ) atTop (𝓝 (κ.real (Ioo (a : ℝ) b))) := by
    rw [← integral_indicator_one measurableSet_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (tent_lip a b n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => tent_tendsto a b z)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have e := tendsto_nhds_unique (lim μ) ((lim ν).congr fun n =>
    (h _ ⟨_, tent_lip a b n⟩ (tent_compact a b n)).symm)
  exact (measureReal_eq_measureReal_iff).1 e

/-! ### Equal laws at time one -/

/-- **U8, equal laws at time one**, from L:goe-step and its hypotheses. -/
theorem equalAtOne (step : StepTarget) (supply : StepSupply) : FlatTransfer.EqualAtOne := by
  intro Ω S₀ _ _ P P' _ _ K K' u₁ u₂ rv
  obtain ⟨S, _, Q, B, _, hB'⟩ := Line.lineExistence 2
  have hB : TwoSidedMotion Q B := twoSidedMotion_iff.2 hB'
  have hy (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (B : S → ℝ → ℝ) (hB : TwoSidedMotion Q B) :=
    supply Ω S₀ S P P' Q K K' B u₁ u₂ rv hB
  have sh₁ : Steps P (stepsOf K) := fun S _ Q _ B hB => (hy S Q B hB).first
  have sh₂ : Steps P' (stepsOf K') := fun S _ Q _ B hB => (hy S Q B hB).second
  have sc := step Ω S₀ S P P' Q _ _ B hB (hy S Q B hB)
  have cr := (hy S Q _ (twoSidedMotion_iff.2 (Line.line_neg hB'))).confinedReverse
  have pr := (hy S Q B hB).pair
  have m₁ : Measurable fun ω => fullOutput (stepsOf K 1 ω) (fun _ => 0) 0 := by
    have k := (sh₁ S Q B hB).kernel
    have e : (fun ω => fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) =
        fun ω => out (stepsOf K 1 ω) (fun _ => 0) 0 :=
      funext fun ω => full_eq_out (k.continuous 1 one_pos le_rfl ω) continuous_const 0
    rw [e]
    exact (measurable_pi_apply 0).comp
      (out_meas (H := fun _ _ => 0) (k.measurable 1 one_pos le_rfl) measurable_const)
  have m₂ : Measurable fun ω => fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0 := by
    have k := (sh₂ S Q B hB).kernel
    have e : (fun ω => fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0) =
        fun ω => out (stepsOf K' 1 ω) (fun _ => 0) 0 :=
      funext fun ω => full_eq_out (k.continuous 1 one_pos le_rfl ω) continuous_const 0
    rw [e]
    exact (measurable_pi_apply 0).comp
      (out_meas (H := fun _ _ => 0) (k.measurable 1 one_pos le_rfl) measurable_const)
  suffices H : ∀ ψ : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L ψ) → HasCompactSupport ψ →
      ∫ ω, ψ (fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) ∂P =
        ∫ ω, ψ (fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0) ∂P' by
    refine ⟨m₁.aemeasurable, m₂.aemeasurable, law_of_tests fun ψ hψ cψ => ?_⟩
    have c : Continuous ψ := hψ.choose_spec.continuous
    have a := integral_map (μ := P) m₁.aemeasurable (f := ψ) c.aestronglyMeasurable
    have b := integral_map (μ := P') m₂.aemeasurable (f := ψ) c.aestronglyMeasurable
    exact a.trans ((H ψ hψ cψ).trans b.symm)
  intro ψ hψ cψ
  obtain ⟨L, lψ⟩ := hψ
  have cont := lψ.continuous
  obtain ⟨M, hM⟩ := cψ.exists_bound_of_continuous cont
  have hM' (z : ℝ) : |ψ z| ≤ M := hM z
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  let θ : (Fin 1 → ℝ) → ℝ := fun v => ψ (v 0)
  have T : Test θ M L := ⟨fun v => hM' _, fun v w => by
    have := lψ.dist_le_mul (v 0) (w 0)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - w) 0) L.2), L.2⟩
  have c0 : 0 < (L : ℝ) + 2 * M + 1 := by have := L.2; positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  set η := ε / 2 / (L + 2 * M + 1) with hηd
  have hη : 0 < η := by positivity
  have ηε : (L + 2 * M * (1 : ℕ)) * η ≤ ε / 2 := by
    have : (L + 2 * M + 1) * η = ε / 2 := by rw [hηd]; field_simp
    push_cast
    linarith
  obtain ⟨ρ₁, r1, n₁⟩ := near_flat (K := K) u₁.evolution.strip hη
  obtain ⟨ρ₂, r2, n₂⟩ := near_flat (K := K') u₂.evolution.strip hη
  let ρ := min ρ₁ ρ₂ / 2
  have ρ0 : 0 < ρ := by positivity
  have two : 2 * ρ = min ρ₁ ρ₂ := by simp only [ρ]; ring
  have out_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {K : Ω → Field} (sh : Steps P (stepsOf K)) {H : ℝ → ℝ} (cH : Continuous H) :
      AEMeasurable (fun ω (_ : Fin 1) => fullOutput (stepsOf K 1 ω) H 0) P := by
    have k := (sh S Q B hB).kernel
    have e : (fun ω => fullOutput (stepsOf K 1 ω) H 0) = fun ω => out (stepsOf K 1 ω) H 0 :=
      funext fun ω => full_eq_out (k.continuous 1 one_pos le_rfl ω) cH 0
    refine (measurable_pi_iff.2 fun _ => ?_).aemeasurable
    rw [e]
    exact (measurable_pi_apply 0).comp
      (out_meas (H := fun _ => H) (k.measurable 1 one_pos le_rfl) measurable_const)
  have near₁ (H : ℝ → ℝ) (cH : Continuous H) (h : ∀ x, |H x| ≤ 2 * ρ * (1 + x ^ 2)) :
      |∫ ω, ψ (fullOutput (stepsOf K 1 ω) H 0) ∂P -
        ∫ ω, ψ (fullOutput (stepsOf K 1 ω) (fun _ => 0) 0) ∂P| ≤ ε / 2 :=
    (sites_change T (out_ae sh₁ cH) (out_ae sh₁ continuous_const) hη fun _ => n₁ H fun x =>
      (h x).trans (mul_le_mul_of_nonneg_right (two ▸ min_le_left _ _) (by positivity))).trans ηε
  have near₂ (H : ℝ → ℝ) (cH : Continuous H) (h : ∀ x, |H x| ≤ 2 * ρ * (1 + x ^ 2)) :
      |∫ ω, ψ (fullOutput (stepsOf K' 1 ω) H 0) ∂P' -
        ∫ ω, ψ (fullOutput (stepsOf K' 1 ω) (fun _ => 0) 0) ∂P'| ≤ ε / 2 :=
    (sites_change T (out_ae sh₂ cH) (out_ae sh₂ continuous_const) hη fun _ => n₂ H fun x =>
      (h x).trans (mul_le_mul_of_nonneg_right (two ▸ min_le_right _ _) (by positivity))).trans ηε
  have t₁ := single_tendsto sh₁ hB ρ0 cont hM'
  have t₂ := single_tendsto sh₂ hB ρ0 cont hM'
  have same := tendsto_nhds_unique t₁ (t₂.congr fun n =>
    (singles_eq (m := n + 1) u₁.evolution u₂.evolution sh₁ sh₂ hB pr cr sc (by omega) ⟨L, lψ⟩ cψ
      (window_lip ρ0 fun i => by unfold width; nlinarith [sq_nonneg ((site i : ℚ) : ℝ)])
      (window_compact fun i => width_pos ρ0 _) fun i => site i).symm)
  have l₁ := localized sh₁ hB ρ0 cont hM' near₁
  have l₂ := localized sh₂ hB ρ0 cont hM' near₂
  rw [same] at l₁
  have mp := mass_pos hB ρ0
  rw [abs_sub_comm] at l₁
  have z := (abs_sub_le _ _ _).trans (add_le_add l₁ l₂)
  rw [← mul_sub, abs_mul, abs_of_pos mp] at z
  rw [zero_add]
  refine le_of_mul_le_mul_left (z.trans_eq ?_) mp
  ring

end TetrominoDeposition.Goe.Equal
