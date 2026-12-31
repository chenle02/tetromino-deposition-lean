/-
Le Chen. The scales, and the mean of the window current against the exponential of an
increment of the input. The parameter is t = h^(1/120): h = t^120, h^(2/3) = t^80, h^(3/5) =
t^72. The spacing is t^76 and half a window is t^76/4. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Fourier
public import TetrominoDeposition.Goe.Jump.Scale
import TetrominoDeposition.Goe.Jump.Extrapolate
import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

/-- Half of a window. -/
def half (t : ℝ) : ℝ := t ^ 76 / 4

/-- The range of t. -/
def Small : Set ℝ := Ioc 0 (1 / 2)

lemma scale_rpow {t : ℝ} (ht : 0 < t) (n : ℕ) (r : ℝ) (h : 120 * r = n) :
    (t ^ 120) ^ r = t ^ n := by
  rw [← Real.rpow_natCast t 120, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t n]
  exact congrArg _ h

lemma half_pos {t : ℝ} (ht : t ∈ Small) : 0 < half t := by
  have := ht.1
  unfold half
  positivity

lemma small_le {t : ℝ} (ht : t ∈ Small) : t ≤ 1 := ht.2.trans (by norm_num)

lemma four_small {t : ℝ} (ht : t ∈ Small) : t ^ 4 ≤ 1 / 4 :=
  (pow_le_pow_left₀ ht.1.le ht.2 4).trans (by norm_num)

lemma scale_le_half {t : ℝ} (ht : t ∈ Small) : t ^ 80 ≤ half t := by
  have h1 := four_small ht
  have h2 : 0 < t ^ 76 := pow_pos ht.1 _
  unfold half
  calc t ^ 80 = t ^ 76 * t ^ 4 := by ring
    _ ≤ t ^ 76 * (1 / 4) := by gcongr
    _ = _ := by ring

lemma ratio_eq {t : ℝ} (ht : t ∈ Small) : 1 / 4 * t⁻¹ ^ 4 * t ^ 80 = half t := by
  have := ht.1.ne'
  unfold half
  field_simp

/-- The probability of the bad event. -/
def bad (C c M t : ℝ) : ℝ := C * (M + 1) * Real.exp (-(c * (1 / 4 * t⁻¹ ^ 4) ^ c))

lemma bad_nonneg {C c M t : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 ≤ bad C c M t := by
  unfold bad; positivity

lemma bad_negl {α : Type*} {D : Set α} {t M : α → ℝ} (ht : Unit01 D t) (hM : Poly D t M)
    {C c : ℝ} (hc : 0 < c) : Negl D t fun a => bad C c (M a) (t a) :=
  Negl.poly_mul ht ((poly_const C).mul ht (hM.add ht (poly_const 1)))
    (negl_exp ht hc (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : 0 < 4))

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- The coupling at the scales in t. -/
theorem scale_coupled [IsProbabilityMeasure P] (hB : TwoSidedMotion Q B)
    (ev : ShortEvolution P K Q B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t θ M : ℝ, t ∈ Small → |θ| ≤ 1 → 1 ≤ M →
      ∀ (n : ℕ) (a b : Fin n → ℝ), n ≤ 3 → (∀ i, a i ≤ b i ∧ b i - a i ≤ M * t ^ 80) →
        (∀ i j, i < j → b i + half t < a j - half t) →
        ∃ (T : Type) (_ : MeasurableSpace T) (U : Measure T) (_ : IsProbabilityMeasure U)
          (k : T → ℝ → ℝ → ℝ) (copy : Fin n → T → ℝ → ℝ → ℝ) (N : Set (T × S)),
          Coupled U P (K (t ^ 120)) B θ (half t) a b k copy N ∧
          (U.prod Q) N ≤ ENNReal.ofReal (bad C c M t) := by
  obtain ⟨C, c, hC, hc, H⟩ := exists_coupled hB.continuous ev.agreement
  refine ⟨C, c, hC, hc, fun t θ M ht hθ hM n a b hn hab hd => ?_⟩
  have e := scale_rpow ht.1 80 (2 / 3) (by norm_num)
  have R1 : 1 ≤ 1 / 4 * t⁻¹ ^ 4 := by
    have h1 := four_small ht
    have h2 : 0 < t ^ 4 := pow_pos ht.1 _
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2]
    linarith
  have := H (t ^ 120) θ M (1 / 4 * t⁻¹ ^ 4) (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (small_le ht))
    hθ hM R1 n a b hn (by simpa only [e] using hab)
  rw [e, ratio_eq ht] at this
  refine this fun i j hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.2 fun x hx hy => absurd (hx.2.trans_lt (hd i j h)) (not_lt.2 hy.1)
  · exact Set.disjoint_left.2 fun x hx hy => absurd (hy.2.trans_lt (hd j i h)) (not_lt.2 hx.1)

lemma kernel_cont (ev : ShortEvolution P K Q B) {t : ℝ} (ht : t ∈ Small) (ω : Ω) :
    Continuous (uncurry (K (t ^ 120) ω)) :=
  ev.kernel.continuous _ (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (small_le ht)) ω

lemma kernel_meas (ev : ShortEvolution P K Q B) {t : ℝ} (ht : t ∈ Small) :
    Measurable (K (t ^ 120)) :=
  ev.kernel.measurable _ (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (small_le ht))

/-- The currents have bounded second moments. -/
theorem current_moment (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) :
    ∃ A : ℝ, 0 < A ∧ ∀ t θ x : ℝ, t ∈ Small → |θ| ≤ 1 →
      eLpNorm (fun p : Ω × S => current (K (t ^ 120) p.1) univ (tilt (B p.2) θ) x) 2 (P.prod Q) ≤
        ENNReal.ofReal A ∧
      ∀ a b : ℝ, a ≤ x - half t → x + half t ≤ b →
        eLpNorm (fun p : Ω × S => current (K (t ^ 120) p.1) (Icc a b) (tilt (B p.2) θ) x) 2
          (P.prod Q) ≤ ENNReal.ofReal A := by
  obtain ⟨A, hA, H⟩ := ev.moments
  refine ⟨A, hA, fun t θ x ht hθ => ?_⟩
  have h0 : 0 < t ^ 120 := pow_pos ht.1 _
  have h1 : t ^ 120 ≤ 1 := pow_le_one₀ ht.1.le (small_le ht)
  have le : ENNReal.ofReal (A * (t ^ 120) ^ (1 / 3 : ℝ)) ≤ ENNReal.ofReal A :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hA.le
      (Real.rpow_le_one h0.le h1 (by norm_num)))
  have e := scale_rpow ht.1 80 (2 / 3) (by norm_num)
  have hp := half_pos ht
  obtain ⟨H1, H2⟩ := H (t ^ 120) θ x h0 h1 hθ
  constructor
  · refine le_trans (le_of_eq ?_) (H1.trans le)
    congr 1
    ext p
    rw [current, ← full_eq_rat (kernel_cont ev ht p.1) (tilt_continuous (hB.continuous p.2) θ)]
    rfl
  · intro a b ha hb
    have s := scale_le_half ht
    refine le_trans (le_of_eq ?_) ((H2 a b (by rw [e]; linarith) (by rw [e]; linarith)).trans le)
    congr 1
    ext p
    rw [current, ← window_eq_rat (fine_Icc (by linarith)) (kernel_cont ev ht p.1)
      (tilt_continuous (hB.continuous p.2) θ)]
    rfl

/-- The exponential density of an increment gives the input a drift, on the product space. -/
theorem weighted_integral [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hB : TwoSidedMotion Q B) {k : Ω → ℝ → ℝ → ℝ} (mk : Measurable k)
    {F : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → ℝ} (mF : Measurable F) (w u d : ℝ) (hd : 0 ≤ d) :
    ∫ p : Ω × S, F (k p.1, B p.2) * Real.exp (w * (B p.2 (u + d) - B p.2 u) - d * w ^ 2)
      ∂P.prod Q =
    ∫ p : Ω × S, F (k p.1, fun x => B p.2 x + w * (|x - u| + |u + d| - |x - (u + d)| - |u|))
      ∂P.prod Q := by
  have s := path_shift hB (n := 1) (fun _ => w) (fun _ => u) (fun _ => u + d)
  simp only [Finset.univ_unique, Finset.sum_singleton] at s
  have mI : Measurable fun σ => B σ (u + d) - B σ u :=
    (value_measurable hB _).sub (value_measurable hB _)
  have v : variance (fun σ => w * (B σ (u + d) - B σ u)) Q / 2 = d * w ^ 2 := by
    rw [variance_const_mul, increment_variance hB, add_sub_cancel_left, abs_of_nonneg hd]
    ring
  rw [v] at s
  set ρ : S → ℝ≥0∞ := fun σ =>
    ENNReal.ofReal (Real.exp (w * (B σ (u + d) - B σ u) - d * w ^ 2)) with hρ
  have mρ : Measurable ρ := by rw [hρ]; fun_prop
  set B' : S → ℝ → ℝ := fun σ x => B σ x + w * (|x - u| + |u + d| - |x - (u + d)| - |u|)
  have mB' : Measurable B' :=
    measurable_pi_iff.2 fun x => (value_measurable hB x).add_const _
  have fin : IsFiniteMeasure (Q.withDensity ρ) := by
    have : IsFiniteMeasure ((Q.withDensity ρ).map B) := by
      rw [s]; exact Measure.isFiniteMeasure_map _ _
    exact ⟨by
      have := measure_lt_top ((Q.withDensity ρ).map B) univ
      rwa [Measure.map_apply hB.measurable MeasurableSet.univ, preimage_univ] at this⟩
  have m1 : Measurable fun p : Ω × S => (k p.1, B p.2) :=
    (mk.comp measurable_fst).prodMk (hB.measurable.comp measurable_snd)
  have m2 : Measurable fun p : Ω × S => (k p.1, B' p.2) :=
    (mk.comp measurable_fst).prodMk (mB'.comp measurable_snd)
  have maps : (P.prod (Q.withDensity ρ)).map (fun p : Ω × S => (k p.1, B p.2)) =
      (P.prod Q).map fun p : Ω × S => (k p.1, B' p.2) := by
    have a1 := Measure.map_prod_map P (Q.withDensity ρ) mk hB.measurable
    have a2 := Measure.map_prod_map P Q mk mB'
    rw [s] at a1
    exact a1.symm.trans a2
  have e1 : ∫ p : Ω × S, F (k p.1, B' p.2) ∂P.prod Q =
      ∫ p : Ω × S, F (k p.1, B p.2) ∂P.prod (Q.withDensity ρ) := by
    rw [← integral_map (φ := fun p : Ω × S => (k p.1, B' p.2)) m2.aemeasurable
      mF.aestronglyMeasurable, ← maps, integral_map m1.aemeasurable mF.aestronglyMeasurable]
  rw [e1, prod_withDensity_right mρ, integral_withDensity_eq_integral_toReal_smul
    (f := fun z : Ω × S => ρ z.2) (mρ.comp measurable_snd)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [hρ, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [mul_comm]

/-- The mean of the window current for a real weight. -/
theorem mean_real [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B)
    (ev : ShortEvolution P K Q B) : ∃ ε : ℝ → ℝ, Negl Small id ε ∧ (∀ t, 0 ≤ ε t) ∧
      ∀ t u a w : ℝ, t ∈ Small → u ≤ a - half t → a + half t ≤ u + t ^ 76 → |w| ≤ 1 / 2 →
        |∫ p : Ω × S, current (K (t ^ 120) p.1) (Icc (a - half t) (a + half t)) (B p.2) a *
          Real.exp (w * (B p.2 (u + t ^ 76) - B p.2 u) - t ^ 76 * w ^ 2) ∂P.prod Q -
            t ^ 120 * w ^ 2| ≤ ε t := by
  obtain ⟨C, c, hC, hc, H⟩ := scale_coupled hB ev
  obtain ⟨A, hA, mom⟩ := current_moment hB ev
  have un : Unit01 Small (id : ℝ → ℝ) := fun t ht => ⟨ht.1, small_le ht⟩
  refine ⟨fun t => 2 * A * √(bad C c 1 t), Negl.poly_mul un (poly_const (2 * A))
    ((bad_negl un (poly_const 1) hc).sqrt un), fun t => by positivity, ?_⟩
  intro t u a w ht hu ha hw
  have hp := half_pos ht
  have ab : a - half t < a + half t := by linarith
  have mk := kernel_meas ev ht
  have hθ : |2 * w| ≤ 1 := by rw [abs_mul, abs_two]; linarith
  have d0 : (0 : ℝ) ≤ t ^ 76 := (pow_pos ht.1 _).le
  rw [weighted_integral hB mk (window_measurable (Icc (a - half t) (a + half t)) a) w u _ d0]
  have e1 : ∫ p : Ω × S, current (K (t ^ 120) p.1) (Icc (a - half t) (a + half t))
      (fun x => B p.2 x + w * (|x - u| + |u + t ^ 76| - |x - (u + t ^ 76)| - |u|)) a ∂P.prod Q =
      ∫ p : Ω × S, current (K (t ^ 120) p.1) (Icc (a - half t) (a + half t))
        (tilt (B p.2) (2 * w)) a ∂P.prod Q := by
    refine integral_congr_ae (.of_forall fun p => ?_)
    refine current_congr (c := w * (-u + |u + t ^ 76| - (u + t ^ 76) - |u|)) ab
      (kernel_cont ev ht p.1) (tilt_continuous (hB.continuous p.2) _) ⟨by linarith, by linarith⟩
      fun x hx => ?_
    rw [abs_of_nonneg (show 0 ≤ x - u by linarith [hx.1]),
      abs_of_nonpos (show x - (u + t ^ 76) ≤ 0 by linarith [hx.2]), tilt]
    ring
  rw [e1]
  obtain ⟨T, mT, U, pU, k, copy, N, cp, small⟩ := H t (2 * w) 1 ht hθ le_rfl 1 (fun _ => a)
    (fun _ => a) (by norm_num) (fun _ => ⟨le_rfl, by
      rw [sub_self]; exact mul_nonneg zero_le_one (pow_pos ht.1 _).le⟩)
    fun i j hij => absurd hij (by omega)
  have mt : Measurable fun q : (ℝ → ℝ → ℝ) × S => (q.1, tilt (B q.2) (2 * w)) :=
    measurable_fst.prodMk ((tilt_measurable hB.measurable _).comp measurable_snd)
  have m1 := (window_measurable (Icc (a - half t) (a + half t)) a).comp mt
  have m2 := (window_measurable univ a).comp mt
  have t1 := transfer_integral (Q := Q) (cp.copyLaw 0) m1
  have t2 := transfer_integral (Q := Q) cp.law m2
  have n1 := transfer_norm (Q := Q) (cp.copyLaw 0) m1
  have n2 := transfer_norm (Q := Q) cp.law m2
  simp only [comp_apply] at t1 t2 n1 n2
  have full : ∫ p : Ω × S, current (K (t ^ 120) p.1) univ (tilt (B p.2) (2 * w)) a ∂P.prod Q =
      t ^ 120 * w ^ 2 := by
    have := ev.mean (t ^ 120) (2 * w) a (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (small_le ht)) hθ
    rw [show t ^ 120 * w ^ 2 = t ^ 120 * (2 * w) ^ 2 / 4 by ring, ← this]
    refine integral_congr_ae (.of_forall fun p => ?_)
    change current _ _ _ _ = _
    rw [current, ← full_eq_rat (kernel_cont ev ht p.1) (tilt_continuous (hB.continuous p.2) _)]
    rfl
  rw [← full, ← t1, ← t2, ← Real.norm_eq_abs]
  obtain ⟨M1, M2⟩ := mom t (2 * w) a ht hθ
  refine integral_change hA.le (bad_nonneg hC.le zero_le_one) (n1.trans_le (M2 _ _ le_rfl le_rfl))
    (n2.trans_le M1) small fun p hp => ?_
  have := cp.agree p hp 0 a ⟨le_rfl, le_rfl⟩
  rw [current, current, this]

/-- The parameters (t, p, u, a) of the mean at an imaginary argument. -/
def MeanRange : Set (ℝ × ℝ × ℝ × ℝ) := {q | q.1 ∈ Small ∧ |q.2.1| ≤ q.1⁻¹ ^ 37 ∧
  q.2.2.1 ≤ q.2.2.2 - half q.1 ∧ q.2.2.2 + half q.1 ≤ q.2.2.1 + q.1 ^ 76}

/-- **The mean of the window current at an imaginary argument** is -h p², up to every power. -/
theorem mean_imag [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B)
    (ev : ShortEvolution P K Q B) :
    Negl MeanRange (fun q => q.1) fun q : ℝ × ℝ × ℝ × ℝ =>
      ∫ p : Ω × S, (current (K (q.1 ^ 120) p.1) (Icc (q.2.2.2 - half q.1) (q.2.2.2 + half q.1))
        (B p.2) q.2.2.2 : ℂ) * wave (q.1 ^ 76) q.2.1 (B p.2 (q.2.2.1 + q.1 ^ 76) - B p.2 q.2.2.1)
          ∂P.prod Q + (q.1 ^ 120 * q.2.1 ^ 2 : ℝ) := by
  obtain ⟨ε, nε, ε0, real⟩ := mean_real hB ev
  obtain ⟨A, hA, mom⟩ := current_moment hB ev
  intro N
  set m := N + 37
  obtain ⟨C₀, h0, ex⟩ := extrapolate m
  obtain ⟨C₁, h1, e1⟩ := nε (N + 37 * (2 * m + 1))
  refine ⟨C₀ * (A + 1) * (2 ^ (2 * m + 1) * (1 + C₁) + 2), by positivity, ?_⟩
  rintro ⟨t, p, u, a⟩ ⟨ht, hp, hu, ha⟩
  dsimp only at ht hp hu ha ⊢
  have t0 := ht.1
  have t1 := small_le ht
  have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 t1
  have i2 : 1 ≤ t⁻¹ ^ 37 := one_le_pow₀ i1
  have s2 : (t ^ 38) ^ 2 = t ^ 76 := by rw [← pow_mul]
  have ps : |p| * t ^ 38 ≤ t := by
    calc |p| * t ^ 38 ≤ t⁻¹ ^ 37 * t ^ 38 := by gcongr
      _ = t := by rw [inv_pow]; field_simp
  have := ex (Ω × S) (P.prod Q)
    (fun p => current (K (t ^ 120) p.1) (Icc (a - half t) (a + half t)) (B p.2) a)
    (fun p => B p.2 (u + t ^ 76) - B p.2 u) (t ^ 38) (t ^ 120) (ε t) A p (by positivity)
    (pow_le_one₀ t0.le t1) (by positivity) (pow_le_one₀ t0.le t1) hA.le (ε0 t) ?_ ?_ ?_
    (ps.trans t1)
  · have eq : ∫ q : Ω × S, (current (K (t ^ 120) q.1) (Icc (a - half t) (a + half t)) (B q.2) a : ℂ)
        * wave (t ^ 76) p (B q.2 (u + t ^ 76) - B q.2 u) ∂P.prod Q + (t ^ 120 * p ^ 2 : ℝ) =
        ∫ q : Ω × S, (current (K (t ^ 120) q.1) (Icc (a - half t) (a + half t)) (B q.2) a : ℂ) *
          Complex.exp (Complex.I * p * (B q.2 (u + t ^ 76) - B q.2 u : ℝ) +
            (t ^ 38 : ℝ) ^ 2 * p ^ 2) ∂P.prod Q + (t ^ 120 : ℝ) * p ^ 2 := by
      congr 1
      · refine integral_congr_ae (.of_forall fun q => ?_)
        dsimp only
        rw [wave]
        congr 3
        rw [← s2]
        push_cast
        ring
      · push_cast
        rfl
    rw [eq]
    refine this.trans ?_
    have b1 : (1 + |p|) ^ (2 * m + 1) ≤ 2 ^ (2 * m + 1) * t⁻¹ ^ (37 * (2 * m + 1)) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have b2 : t⁻¹ ^ (37 * (2 * m + 1)) * (t ^ 38) ^ (2 * m) ≤ t ^ N := by
      have : t⁻¹ ^ (37 * (2 * m + 1)) * (t ^ 38) ^ (2 * m) = t ^ (2 * N + 37) := by
        rw [inv_pow, ← pow_mul, inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_add]
        congr 1
        omega
      rw [this]
      exact pow_le_pow_of_le_one t0.le t1 (by omega)
    have b3 : t⁻¹ ^ (37 * (2 * m + 1)) * ε t ≤ C₁ * t ^ N := by
      have a1 := (Real.le_norm_self _).trans (e1 t ht)
      calc _ ≤ t⁻¹ ^ (37 * (2 * m + 1)) * (C₁ * t ^ (N + 37 * (2 * m + 1))) := by gcongr; exact a1
        _ = C₁ * t ^ N * (t⁻¹ * t) ^ (37 * (2 * m + 1)) := by rw [pow_add, mul_pow]; ring
        _ = _ := by rw [inv_mul_cancel₀ t0.ne', one_pow, mul_one]
    have b4 : (1 + |p| ^ 2) * (|p| * t ^ 38) ^ (2 * m) ≤ 2 * t ^ N := by
      have a1 : 1 + |p| ^ 2 ≤ 2 * t⁻¹ ^ 74 := by
        have := pow_le_pow_left₀ (abs_nonneg p) hp 2
        rw [← pow_mul] at this
        have := one_le_pow₀ i1 (n := 74)
        linarith
      calc _ ≤ (2 * t⁻¹ ^ 74) * t ^ (2 * m) := by gcongr
        _ = 2 * t ^ (2 * N) := by
          rw [show 2 * m = 2 * N + 74 by omega, pow_add, inv_pow]
          field_simp
        _ ≤ _ := by gcongr 2 * ?_; exact pow_le_pow_of_le_one t0.le t1 (by omega)
    calc _ ≤ C₀ * (A + 1) * (2 ^ (2 * m + 1) * t⁻¹ ^ (37 * (2 * m + 1)) *
          ((t ^ 38) ^ (2 * m) + ε t) + 2 * t ^ N) := by
          have := ε0 t
          gcongr
      _ = C₀ * (A + 1) * (2 ^ (2 * m + 1) * (t⁻¹ ^ (37 * (2 * m + 1)) * (t ^ 38) ^ (2 * m) +
          t⁻¹ ^ (37 * (2 * m + 1)) * ε t) + 2 * t ^ N) := by ring
      _ ≤ C₀ * (A + 1) * (2 ^ (2 * m + 1) * (t ^ N + C₁ * t ^ N) + 2 * t ^ N) := by gcongr
      _ = _ := by ring
  · have ls : HasLaw (Prod.snd : Ω × S → S) Q (P.prod Q) :=
      ⟨measurable_snd.aemeasurable, by
        have := Measure.map_snd_prod (μ := P) (ν := Q)
        rwa [measure_univ, one_smul] at this⟩
    have l := (increment_law hB u (u + t ^ 76)).comp ls
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)] at l
    rw [s2]
    exact l
  · have := (mom t 0 a ht (by simp)).2 _ _ le_rfl le_rfl
    simpa only [tilt_zero] using this
  · intro w hw
    rw [s2]
    exact real t u a w ht hu ha hw

end TetrominoDeposition.Goe.Jump
