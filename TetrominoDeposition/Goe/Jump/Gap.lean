/-
Le Chen. L:goe-gap for two abstract kernels: the separated pair has the same law for the two
kernels, up to every power of h, on every measurable set. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Split

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Two events that agree off a small event. -/
lemma event_close {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E E' N : Set X} {ε : ℝ} (hε : 0 ≤ ε) (hN : μ N ≤ ENNReal.ofReal ε)
    (h : ∀ x ∉ N, x ∈ E ↔ x ∈ E') : |μ.real E - μ.real E'| ≤ ε := by
  have n : μ.real N ≤ ε := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε hN
  have a (E E' : Set X) (h : ∀ x ∉ N, x ∈ E → x ∈ E') : μ.real E ≤ μ.real E' + ε := by
    have : E ⊆ E' ∪ N := fun x hx => by
      by_cases hn : x ∈ N
      · exact Or.inr hn
      · exact Or.inl (h x hn hx)
    exact (measureReal_mono this).trans ((measureReal_union_le _ _).trans (by linarith))
  rw [abs_le]
  constructor
  · linarith [a E' E fun x hx => (h x hx).2]
  · linarith [a E E' fun x hx => (h x hx).1]

/-- Chebyshev. -/
lemma tail_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {A M : ℝ} (hA : 0 ≤ A) (hM : 0 < M) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal A) :
    μ.real {x | M < |f x|} ≤ (M⁻¹ * A) ^ 2 := by
  have c := meas_ge_le_mul_pow_eLpNorm_eNorm μ (p := 2) two_ne_zero ENNReal.ofNat_ne_top (f := f)
    (ε := ENNReal.ofReal M) (by simpa using hM) (fun h => absurd h ENNReal.ofReal_ne_top)
  have s : μ {x | M < |f x|} ≤ ENNReal.ofReal ((M⁻¹ * A) ^ 2) := by
    refine (measure_mono fun x hx => ?_).trans (c.trans ?_)
    · change ENNReal.ofReal M ≤ ‖f x‖ₑ
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
    · rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two, ← mul_pow,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos hM]
      exact pow_le_pow_left (mul_le_mul_right h _) 2
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) s

/-- The separated pair, with the first site b of the right profile. -/
def sepPair (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (h a z b e : ℝ) (p : Ω × S) :
    (Icc a z → ℝ) × (Icc b e → ℝ) :=
  (fun x => B p.2 x - B p.2 z, fun y => fullOutput (K h p.1) (fun x => B p.2 x - B p.2 z) y)

/-- The full output is replaced by the output of the window. -/
theorem sep_window (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t a z b e : ℝ, t ∈ Small → b ≤ e → e - b ≤ t⁻¹ ^ m →
      ∀ E : Set ((Icc a z → ℝ) × (Icc b e → ℝ)), MeasurableSet E →
        |(P.prod Q).real {p | sepPair K B (t ^ 120) a z b e p ∈ E} -
          (P.prod Q).real {p | (leftPart a z (B p.2),
            shifted t z b e (K (t ^ 120) p.1, B p.2)) ∈ E}| ≤ bad C c (t⁻¹ ^ (m + 80)) t := by
  obtain ⟨C, c, hC, hc, H⟩ := scale_coupled hB ev
  refine ⟨C, c, hC, hc, fun t a z b e ht hbe hm E mE => ?_⟩
  have h := half_pos ht
  have t0 := ht.1
  have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 (small_le ht)
  have len : e - b ≤ t⁻¹ ^ (m + 80) * t ^ 80 := by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ t0.ne', one_pow, mul_one]
    exact hm
  obtain ⟨T, mT, W, pW, k, copy, N, cp, small⟩ := H t 0 (t⁻¹ ^ (m + 80)) ht (by simp)
    (one_le_pow₀ i1) 1 (fun _ => b) (fun _ => e) (by norm_num) (fun _ => ⟨hbe, len⟩)
    fun i j hij => absurd hij (by omega)
  -- the two events, for a kernel and an input
  let f₁ : (ℝ → ℝ → ℝ) × S → (Icc a z → ℝ) × (Icc b e → ℝ) := fun q =>
    (leftPart a z (B q.2), fun y => outp y (q.1, B q.2) - B q.2 z)
  let f₂ : (ℝ → ℝ → ℝ) × S → (Icc a z → ℝ) × (Icc b e → ℝ) := fun q =>
    (leftPart a z (B q.2), shifted t z b e (q.1, B q.2))
  have mf₁ : Measurable f₁ := ((leftPart_meas hB a z).comp measurable_snd).prodMk
    (measurable_pi_iff.2 fun y => ((outp_meas y).comp (mq hB)).sub
      ((value_measurable hB z).comp measurable_snd))
  have mf₂ : Measurable f₂ := ((leftPart_meas hB a z).comp measurable_snd).prodMk
    ((shifted_meas t z b e).comp (mq hB))
  have e1 : (P.prod Q).real {p | sepPair K B (t ^ 120) a z b e p ∈ E} =
      (P.prod Q).real {p | f₁ (K (t ^ 120) p.1, p.2) ∈ E} := by
    refine measureReal_congr ?_
    filter_upwards [ev.output (t ^ 120) 0 (pow_pos t0 _) (pow_le_one₀ t0.le (small_le ht))
      (by simp)] with p hp
    have : sepPair K B (t ^ 120) a z b e p = f₁ (K (t ^ 120) p.1, p.2) := by
      refine Prod.ext rfl (funext fun y => ?_)
      have bd := hp.1 y
      simp only [zero_mul, add_zero] at bd
      have s := (OrderIso.addRight (-B p.2 z)).map_ciSup bd
      simp only [OrderIso.addRight_apply] at s
      change fullOutput _ _ _ = ratOutput _ _ _ _ - _
      rw [← full_eq_rat (kernel_cont ev ht p.1) (hB.continuous p.2), sub_eq_add_neg]
      refine Eq.trans ?_ s.symm
      unfold fullOutput
      exact iSup_congr fun x => by ring
    change sepPair K B (t ^ 120) a z b e p ∈ E ↔ f₁ (K (t ^ 120) p.1, p.2) ∈ E
    rw [this]
  have tr {k' : T → ℝ → ℝ → ℝ} (law : IdentDistrib k' (K (t ^ 120)) W P)
      {f : (ℝ → ℝ → ℝ) × S → (Icc a z → ℝ) × (Icc b e → ℝ)} (mf : Measurable f) :
      (W.prod Q).real {p | f (k' p.1, p.2) ∈ E} =
        (P.prod Q).real {p | f (K (t ^ 120) p.1, p.2) ∈ E} := by
    have := (joint_law (Q := Q) law).measure_mem_eq (mf mE)
    rw [measureReal_def, measureReal_def]
    exact congrArg _ this
  rw [e1, ← tr cp.law mf₁]
  change |_ - (P.prod Q).real {p | f₂ (K (t ^ 120) p.1, p.2) ∈ E}| ≤ _
  rw [← tr (cp.copyLaw 0) mf₂]
  refine event_close (bad_nonneg hC.le (by positivity)) small fun p hp => ?_
  have : f₁ (k p.1, p.2) = f₂ (copy 0 p.1, p.2) := by
    refine Prod.ext rfl (funext fun y => ?_)
    have g := cp.agree p hp 0 y y.2
    simp only [tilt_zero] at g
    simp only [f₁, f₂, outp, shifted, fld, g]
    ring
  change f₁ (k p.1, p.2) ∈ E ↔ f₂ (copy 0 p.1, p.2) ∈ E
  rw [this]

/-- The value of the shifted field at b has a bounded second moment. -/
lemma shifted_tail (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) :
    ∃ A : ℝ, 0 < A ∧ ∀ (t z b e M : ℝ) (hbe : b ≤ e), t ∈ Small → z ≤ b - half t → b - z ≤ 1 →
      0 < M → moved (b - half t - z) (prof P Q K B t b e)
        {f | M < |f ⟨b, left_mem_Icc.2 hbe⟩|} ≤ (M⁻¹ * A) ^ 2 := by
  obtain ⟨A, hA, mom⟩ := current_moment hB ev
  have e8 := Real.exp_pos 8
  refine ⟨A + 2 * Real.exp 8, by positivity, fun t z b e M hbe ht hz hb hM => ?_⟩
  have h := half_pos ht
  have mE : MeasurableSet {f : Icc b e → ℝ | M < |f ⟨b, left_mem_Icc.2 hbe⟩|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))
  rw [← shifted_event hB ev ht hz hbe mE]
  refine tail_bound (f := fun p : Ω × S => shifted t z b e (K (t ^ 120) p.1, B p.2)
    ⟨b, left_mem_Icc.2 hbe⟩) (by positivity) hM ?_
  have n1 := (mom t 0 b ht (by simp)).2 (b - half t) (e + half t) le_rfl (by linarith)
  simp only [tilt_zero] at n1
  have n2 : eLpNorm (fun p : Ω × S => B p.2 b - B p.2 z) 2 (P.prod Q) ≤
      ENNReal.ofReal (2 * Real.exp 8) := by
    rw [snd_norm (f := fun σ => B σ b - B σ z)
      ((value_measurable hB _).sub (value_measurable hB _))]
    exact increment_moment hB (by linarith) hb
  have s := (eLpNorm_add_le (μ := P.prod Q) (p := 2)
    (f := fun p : Ω × S => current (K (t ^ 120) p.1) (Icc (b - half t) (e + half t)) (B p.2) b)
    (g := fun p : Ω × S => B p.2 b - B p.2 z) one_le_two).trans (add_le_add n1 n2)
  rw [← ENNReal.ofReal_add hA.le (by positivity)] at s
  refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 (P.prod Q)) (funext fun p => ?_)) s
  simp only [Pi.add_apply, shifted, fld, current]
  ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The twisted mean of the law of the field. -/
lemma prof_twist (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ} (ht : t ∈ Small)
    {b e : ℝ} (hbe : b ≤ e) {U : (Icc b e → ℝ) → ℂ} (mU : Measurable U) (p : ℝ) :
    twist (prof P Q K B t b e) (fun f => f ⟨b, left_mem_Icc.2 hbe⟩)
      (fun f => U fun j => f j - f ⟨b, left_mem_Icc.2 hbe⟩) p =
      (Real.exp (-(p ^ 2 * half t)) : ℂ) * rmean P Q K B ⟨t, -p, b, e, U⟩ := by
  have m : Measurable fun f : Icc b e → ℝ =>
      Complex.exp (-(Complex.I * p * f ⟨b, left_mem_Icc.2 hbe⟩)) *
        U fun j => f j - f ⟨b, left_mem_Icc.2 hbe⟩ := by
    have a1 : Measurable fun f : Icc b e → ℝ => f ⟨b, left_mem_Icc.2 hbe⟩ :=
      measurable_pi_apply _
    have a2 := mU.comp (incr_meas hbe)
    exact (by fun_prop : Measurable fun f : Icc b e → ℝ =>
      Complex.exp (-(Complex.I * p * f ⟨b, left_mem_Icc.2 hbe⟩))).mul a2
  rw [twist, prof, integral_map (field_meas hB ev ht b e).aemeasurable m.aestronglyMeasurable,
    rmean, dite_eq_left hbe, avg, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [rprod, wave]
  rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

section Two

variable {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
  {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ} {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ}

/-- The laws of the two fields, moved by the normal variable, on every event. -/
theorem moved_two (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev₂ : ShortEvolution P₂ K₂ Q B) (m N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t z b e : ℝ, t ∈ Small → b = z + t ^ 72 → b ≤ e → e - b ≤ t⁻¹ ^ m →
      ∀ E : Set (Icc b e → ℝ), MeasurableSet E →
        |moved (b - half t - z) (prof P₁ Q K₁ B t b e) E -
          moved (b - half t - z) (prof P₂ Q K₂ B t b e) E| ≤ C * t ^ N := by
  obtain ⟨A₁, hA₁, T₁⟩ := shifted_tail hB ev₁
  obtain ⟨A₂, hA₂, T₂⟩ := shifted_tail hB ev₂
  have un : Unit01 Small (id : ℝ → ℝ) := fun t ht => ⟨ht.1, small_le ht⟩
  obtain ⟨D, hD, R⟩ := ((right_mean hB ev₁ m).sub (right_mean hB ev₂ m)) (2 * N + 36)
  obtain ⟨F, hF, X⟩ := negl_exp un (c := 1) (κ := 1 / 4) one_pos (by norm_num)
    (by norm_num : 0 < 2) (2 * N + 36)
  refine ⟨A₁ ^ 2 + A₂ ^ 2 + (D + 2 * F) * 4 * 2, by positivity,
    fun t z b e ht hb hbe hm E mE => ?_⟩
  have h := half_pos ht
  have d := half_eq t
  have t0 := ht.1
  have t1 := small_le ht
  have t4 := four_small ht
  have g0 : 0 < t ^ 72 := pow_pos t0 _
  have g1 : t ^ 72 ≤ 1 := pow_le_one₀ t0.le t1
  have dg : t ^ 76 ≤ t ^ 72 * (1 / 4) := by
    rw [show t ^ 76 = t ^ 72 * t ^ 4 by ring]
    gcongr
  set v := b - half t - z with hv
  have v1 : t ^ 72 / 2 ≤ v := by rw [hv, hb]; linarith
  have v0 : 0 < v := by linarith
  have hz : z ≤ b - half t := by linarith
  have pr₁ := prof_prob hB ev₁ ht b e
  have pr₂ := prof_prob hB ev₂ ht b e
  let i : Icc b e := ⟨b, left_mem_Icc.2 hbe⟩
  let M : ℝ := t⁻¹ ^ N
  have M0 : 0 < M := by positivity
  let Cc : Set (Icc b e → ℝ) := {f | M < |f i|}
  have mC : MeasurableSet Cc :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply _))
  have cut (ν : Measure (Icc b e → ℝ)) [IsProbabilityMeasure ν] :
      moved v ν (E \ Cc) ≤ moved v ν E ∧ moved v ν E ≤ moved v ν (E \ Cc) + moved v ν Cc := by
    constructor
    · exact measureReal_mono fun q hq => hq.1
    · refine (measureReal_mono fun q hq => ?_).trans (measureReal_union_le _ _)
      by_cases hc : (fun j => q.1 + q.2 j) ∈ Cc
      · exact Or.inr hc
      · exact Or.inl ⟨hq, hc⟩
  have tl₁ : moved v (prof P₁ Q K₁ B t b e) Cc ≤ (M⁻¹ * A₁) ^ 2 :=
    T₁ t z b e M hbe ht hz (by rw [hb]; linarith) M0
  have tl₂ : moved v (prof P₂ Q K₂ B t b e) Cc ≤ (M⁻¹ * A₂) ^ 2 :=
    T₂ t z b e M hbe ht hz (by rw [hb]; linarith) M0
  have Mi : M⁻¹ = t ^ N := by simp only [M, inv_pow, inv_inv]
  have key := moved_close (ν := prof P₁ Q K₁ B t b e) (ν' := prof P₂ Q K₂ B t b e)
    (T := t⁻¹ ^ 37) (δ := D * t ^ (2 * N + 36)) (M := M) v0 (by positivity) (by positivity)
    M0.le i (fun U mU bU p hp => ?_) (mE.diff mC) fun f hf => not_lt.1 hf.2
  · obtain ⟨a1, a2⟩ := cut (prof P₁ Q K₁ B t b e)
    obtain ⟨a3, a4⟩ := cut (prof P₂ Q K₂ B t b e)
    rw [Mi] at tl₁ tl₂
    have pN : (t ^ N) ^ 2 ≤ t ^ N := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one t0.le t1 (by omega)
    have q₁ : (t ^ N * A₁) ^ 2 ≤ A₁ ^ 2 * t ^ N := by
      rw [mul_pow, mul_comm]; gcongr
    have q₂ : (t ^ N * A₂) ^ 2 ≤ A₂ ^ 2 * t ^ N := by
      rw [mul_pow, mul_comm]; gcongr
    have x1 : Real.exp (-(v / 2 * (t⁻¹ ^ 37) ^ 2)) ≤ F * t ^ (2 * N + 36) := by
      have := X t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
      refine le_trans (Real.exp_le_exp.2 ?_) this
      rw [Real.rpow_one, one_mul, neg_le_neg_iff]
      calc 1 / 4 * (id t)⁻¹ ^ 2 = t ^ 72 / 2 / 2 * (t⁻¹ ^ 37) ^ 2 := by
            simp only [id]
            rw [inv_pow, inv_pow]
            field_simp
            ring
        _ ≤ _ := by gcongr
    have x2 : √(Real.pi / (v / 2)) ≤ 4 * t⁻¹ ^ 36 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      calc Real.pi ≤ 4 := Real.pi_le_four
        _ = (4 * t⁻¹ ^ 36) ^ 2 * (t ^ 72 / 2 / 2) := by
          rw [inv_pow]
          field_simp
          ring
        _ ≤ _ := by gcongr
    have x3 : (D * t ^ (2 * N + 36) + 2 * Real.exp (-(v / 2 * (t⁻¹ ^ 37) ^ 2))) *
        √(Real.pi / (v / 2)) * (2 * M) ≤ (D + 2 * F) * 4 * 2 * t ^ N := by
      calc _ ≤ (D * t ^ (2 * N + 36) + 2 * (F * t ^ (2 * N + 36))) * (4 * t⁻¹ ^ 36) *
            (2 * M) := by gcongr
        _ = (D + 2 * F) * 4 * 2 * t ^ N * ((t⁻¹ * t) ^ N * (t⁻¹ * t) ^ 36) := by
          simp only [M, mul_pow]
          ring
        _ = _ := by rw [inv_mul_cancel₀ t0.ne', one_pow, one_pow, one_mul, mul_one]
    have k := abs_le.1 (key.trans x3)
    have z₁ : 0 ≤ A₁ ^ 2 * t ^ N := by positivity
    have z₂ : 0 ≤ A₂ ^ 2 * t ^ N := by positivity
    rw [abs_le]
    constructor <;> nlinarith [k.1, k.2]
  · have r := R ⟨t, -p, b, e, U⟩ ⟨ht, by rw [abs_neg]; exact hp, hbe, hm, mU, bU⟩
    dsimp only at r
    rw [sub_sub_sub_cancel_right] at r
    change ‖twist _ (fun f : Icc b e → ℝ => f ⟨b, left_mem_Icc.2 hbe⟩)
      (fun f : Icc b e → ℝ => U fun j => f j - f ⟨b, left_mem_Icc.2 hbe⟩) p -
      twist _ (fun f : Icc b e → ℝ => f ⟨b, left_mem_Icc.2 hbe⟩)
      (fun f : Icc b e → ℝ => U fun j => f j - f ⟨b, left_mem_Icc.2 hbe⟩) p‖ ≤ _
    rw [prof_twist hB ev₁ ht hbe mU, prof_twist hB ev₂ ht hbe mU, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans r
    have : 0 ≤ p ^ 2 * half t := by positivity
    linarith

/-- The comparison at the scale t. -/
theorem gap_scale (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev₂ : ShortEvolution P₂ K₂ Q B) (m N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t a z b e : ℝ, t ∈ Small → a ≤ z → b = z + t ^ 72 → b ≤ e →
      e - b ≤ t⁻¹ ^ m → ∀ E : Set ((Icc a z → ℝ) × (Icc b e → ℝ)), MeasurableSet E →
        |(P₁.prod Q).real {p | sepPair K₁ B (t ^ 120) a z b e p ∈ E} -
          (P₂.prod Q).real {p | sepPair K₂ B (t ^ 120) a z b e p ∈ E}| ≤ C * t ^ N := by
  have un : Unit01 Small (id : ℝ → ℝ) := fun t ht => ⟨ht.1, small_le ht⟩
  obtain ⟨C₁, c₁, h₁, k₁, W₁⟩ := sep_window hB ev₁ m
  obtain ⟨C₂, c₂, h₂, k₂, W₂⟩ := sep_window hB ev₂ m
  obtain ⟨D₁, d₁, B₁⟩ := bad_negl un (poly_inv un (m + 80)) (C := C₁) k₁ N
  obtain ⟨D₂, d₂, B₂⟩ := bad_negl un (poly_inv un (m + 80)) (C := C₂) k₂ N
  obtain ⟨F, hF, V⟩ := moved_two hB ev₁ ev₂ m N
  refine ⟨D₁ + D₂ + F, by positivity, fun t a z b e ht ha hb hbe hm E mE => ?_⟩
  have h := half_pos ht
  have d := half_eq t
  have t0 := ht.1
  have dg : t ^ 76 ≤ t ^ 72 := pow_le_pow_of_le_one t0.le (small_le ht) (by norm_num)
  have hz : z ≤ b - half t := by rw [hb]; linarith
  have w₁ := (W₁ t a z b e ht hbe hm E mE).trans ((Real.le_norm_self _).trans (B₁ t ht))
  have w₂ := (W₂ t a z b e ht hbe hm E mE).trans ((Real.le_norm_self _).trans (B₂ t ht))
  obtain ⟨i₁, e₁⟩ := pair_event hB ev₁ ht ha hz hbe mE
  obtain ⟨i₂, e₂⟩ := pair_event hB ev₂ ht ha hz hbe mE
  have : IsProbabilityMeasure (Q.map fun σ => leftPart a z (B σ)) :=
    map_prob (leftPart_meas hB a z).aemeasurable
  have mid : |(P₁.prod Q).real {p | (leftPart a z (B p.2),
      shifted t z b e (K₁ (t ^ 120) p.1, B p.2)) ∈ E} -
      (P₂.prod Q).real {p | (leftPart a z (B p.2),
        shifted t z b e (K₂ (t ^ 120) p.1, B p.2)) ∈ E}| ≤ F * t ^ N := by
    rw [e₁, e₂, ← integral_sub i₁ i₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := F * t ^ N) (.of_forall fun w => ?_)).trans
      (by simp)
    exact V t z b e ht hb hbe hm _ ((measurable_const.prodMk measurable_id) mE)
  simp only [id] at w₁ w₂
  rw [abs_le] at w₁ w₂ mid ⊢
  constructor <;> nlinarith [w₁.1, w₁.2, w₂.1, w₂.2, mid.1, mid.2]

end Two

/-- **L:goe-gap** for two abstract kernels. -/
theorem relativeLevel : RelativeLevelTarget := by
  intro Ω₁ Ω₂ S _ _ _ P₁ P₂ Q _ _ _ K₁ K₂ B hB ev₁ ev₂ A hA N
  obtain ⟨m, hm⟩ := exists_nat_ge (120 * A)
  obtain ⟨C, hC, H⟩ := gap_scale hB ev₁ ev₂ (m + 1) (120 * N)
  refine ⟨C + 2 ^ (120 * N), fun h a z e h0 h1 ha haz hze he E mE => ?_⟩
  obtain ⟨t, t0, rfl⟩ : ∃ t : ℝ, 0 < t ∧ h = t ^ 120 := ⟨h ^ (1 / 120 : ℝ), by positivity, by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num⟩
  have t1 : t ≤ 1 := by
    by_contra hc
    exact absurd h1 (not_le.2 (one_lt_pow₀ (not_le.1 hc) (by norm_num)))
  rw [← pow_mul]
  have pN : 0 < t ^ (120 * N) := by positivity
  rcases le_or_gt t (1 / 2) with ht | ht
  · have g : (t ^ 120) ^ (3 / 5 : ℝ) = t ^ 72 := scale_rpow t0 72 _ (by norm_num)
    have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 t1
    have pw : (t ^ 120) ^ (-A) ≤ t⁻¹ ^ m := by
      rw [← Real.rpow_natCast t 120, ← Real.rpow_mul t0.le, ← Real.rpow_natCast t⁻¹ m,
        Real.inv_rpow t0.le, ← Real.rpow_neg t0.le]
      refine Real.rpow_le_rpow_of_exponent_ge t0 t1 ?_
      push_cast
      linarith
    have i2 : 2 ≤ t⁻¹ := by
      rw [le_inv_comm₀ two_pos t0]
      linarith
    have len : e - (z + (t ^ 120) ^ (3 / 5 : ℝ)) ≤ t⁻¹ ^ (m + 1) := by
      have : 0 < (t ^ 120) ^ (3 / 5 : ℝ) := by positivity
      have q0 : 0 < t⁻¹ ^ m := by positivity
      have q1 := mul_le_mul_of_nonneg_left i2 q0.le
      rw [pow_succ t⁻¹ m]
      linarith
    refine (H t a z (z + (t ^ 120) ^ (3 / 5 : ℝ)) e ⟨t0, ht⟩ haz (by rw [g]) hze len E mE).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) pN.le
  · have one : 1 ≤ 2 ^ (120 * N) * t ^ (120 * N) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    have tr : |(P₁.prod Q).real {p | separatedPair K₁ B (t ^ 120) a z e p ∈ E} -
        (P₂.prod Q).real {p | separatedPair K₂ B (t ^ 120) a z e p ∈ E}| ≤ 1 := by
      have a1 := measureReal_nonneg (μ := P₁.prod Q)
        (s := {p | separatedPair K₁ B (t ^ 120) a z e p ∈ E})
      have a2 := measureReal_nonneg (μ := P₂.prod Q)
        (s := {p | separatedPair K₂ B (t ^ 120) a z e p ∈ E})
      have a3 := measureReal_le_one (μ := P₁.prod Q)
        (s := {p | separatedPair K₁ B (t ^ 120) a z e p ∈ E})
      have a4 := measureReal_le_one (μ := P₂.prod Q)
        (s := {p | separatedPair K₂ B (t ^ 120) a z e p ∈ E})
      rw [abs_le]
      constructor <;> linarith
    refine tr.trans (one.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) pN.le

end TetrominoDeposition.Goe.Jump
