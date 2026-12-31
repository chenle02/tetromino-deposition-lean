/-
Le Chen. Stationarity of the output over the cells [a,a+d] and [a+d,a+2d], written with three
independent copies of the kernel: the two identities for the phase. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Phase
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- The derivative of the phase in p. -/
def dphase (P : Measure Ω) (Q : Measure S) (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ)
    (t p a : ℝ) : ℂ :=
  avg P Q (K (t ^ 120)) B fun q => dwave (t ^ 76 - half t) p (lft t a q)

/-- The mean of the wave of the right part. -/
def right (P : Measure Ω) (Q : Measure S) (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ)
    (t p y : ℝ) : ℂ :=
  avg P Q (K (t ^ 120)) B fun q => wave (half t) p (rgt t y q)

/-- The mean of the current at a+d against the wave of the middle block. -/
def middle (P : Measure Ω) (Q : Measure S) (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ)
    (t p a : ℝ) : ℂ :=
  avg P Q (K (t ^ 120)) B fun q => (wcur t (a + t ^ 76) q : ℂ) *
    wave (t ^ 76) p (q.2 (a + 2 * t ^ 76 - half t) - q.2 (a + t ^ 76 - half t))

lemma freq_small {t p : ℝ} (ht : t ∈ Small) (hp : |p| ≤ t⁻¹ ^ 37) : p ^ 2 * t ^ 76 ≤ 1 / 4 := by
  have t0 := ht.1
  have h := pow_le_pow_left₀ (abs_nonneg p) hp 2
  rw [sq_abs, ← pow_mul] at h
  calc p ^ 2 * t ^ 76 ≤ t⁻¹ ^ (37 * 2) * t ^ 76 := by gcongr
    _ = t ^ 2 := by rw [inv_pow]; field_simp
    _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ t0.le ht.2 2
    _ = _ := by norm_num

lemma wave_bound {t p v : ℝ} (ht : t ∈ Small) (hp : |p| ≤ t⁻¹ ^ 37) (hv : v ≤ 2 * t ^ 76)
    (x : ℝ) : ‖wave v p x‖ ≤ 3 := by
  rw [wave_norm]
  refine (Real.exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans (by linarith [Real.exp_one_lt_d9])
  have := mul_le_mul_of_nonneg_left hv (sq_nonneg p)
  linarith [freq_small ht hp]

lemma freq_mul {t p : ℝ} (ht : t ∈ Small) (hp : |p| ≤ t⁻¹ ^ 37) {v : ℝ} (h0 : 0 ≤ v)
    (hv : v ≤ t ^ 76) : |2 * p * v| ≤ 2 := by
  have t0 := ht.1
  rw [abs_mul, abs_mul, abs_two, abs_of_nonneg h0]
  have : |p| * v ≤ 1 := by
    calc |p| * v ≤ t⁻¹ ^ 37 * t ^ 76 := by gcongr
      _ = t ^ 39 := by rw [inv_pow]; field_simp
      _ ≤ 1 := pow_le_one₀ t0.le (small_le ht)
  linarith

lemma factor_bound {t p v v' : ℝ} (ht : t ∈ Small) (hp : |p| ≤ t⁻¹ ^ 37) (h0 : 0 ≤ v)
    (hv : v ≤ t ^ 76) (hv' : v' ≤ 2 * t ^ 76) (x y : ℝ) :
    ‖(Complex.I * x + (2 * p * v : ℝ)) * wave v' p y‖ ≤ 3 * (|x| + 2) := by
  rw [norm_mul, mul_comm]
  refine mul_le_mul (wave_bound ht hp hv' y) ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    (by norm_num)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith [freq_mul ht hp h0 hv]

/-- The law of two output increments. -/
theorem stationary_pair (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ}
    (ht : t ∈ Small) {ψ : ℝ × ℝ → ℂ} (mψ : Measurable ψ) (x y z : ℝ) :
    ∫ p : Ω × S, ψ (ratOutput (K (t ^ 120) p.1) univ (B p.2) y -
        ratOutput (K (t ^ 120) p.1) univ (B p.2) x,
      ratOutput (K (t ^ 120) p.1) univ (B p.2) z - ratOutput (K (t ^ 120) p.1) univ (B p.2) x)
        ∂P.prod Q = ∫ σ, ψ (B σ y - B σ x, B σ z - B σ x) ∂Q := by
  have h := ev.stationary (t ^ 120) (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (small_le ht))
  have m : Measurable fun g : ℝ → ℝ => ψ (g y - g x, g z - g x) :=
    mψ.comp (((measurable_pi_apply y).sub (measurable_pi_apply x)).prodMk
      ((measurable_pi_apply z).sub (measurable_pi_apply x)))
  have e := (h.comp m).integral_eq
  simp only [comp_apply] at e
  rw [← e]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have r (y : ℝ) := full_eq_rat (kernel_cont ev ht p.1) (hB.continuous p.2) y
  simp only [r, sub_sub_sub_cancel_right]

lemma snd_norm {T : Type} [MeasurableSpace T] {U : Measure T} [IsProbabilityMeasure U]
    [IsProbabilityMeasure Q] {f : S → ℝ} (mf : Measurable f) :
    eLpNorm (fun p : T × S => f p.2) 2 (U.prod Q) = eLpNorm f 2 Q :=
  eLpNorm_comp_measurePreserving mf.aestronglyMeasurable measurePreserving_snd

lemma pt_meas {T : Type} [MeasurableSpace T] {U : Measure T} [IsProbabilityMeasure U]
    [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B) {k : T → ℝ → ℝ → ℝ}
    (h : AEMeasurable k U) : AEMeasurable (fun p : T × S => ((k p.1, B p.2) : Pt)) (U.prod Q) :=
  (measurable_fst.prodMk (hB.measurable.comp measurable_snd)).comp_aemeasurable (pair_map h).1

/-- Three functions with a second moment. -/
lemma three_moment {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} {g₁ g₂ g₃ : X → ℝ} {A : ℝ} (hA : 0 ≤ A) (mf : AEStronglyMeasurable f μ)
    (h₁ : eLpNorm g₁ 2 μ ≤ ENNReal.ofReal A) (h₂ : eLpNorm g₂ 2 μ ≤ ENNReal.ofReal A)
    (h₃ : eLpNorm g₃ 2 μ ≤ ENNReal.ofReal A)
    (h : ∀ x, ‖f x‖ ≤ 3 * (|g₁ x + g₂ x - g₃ x| + 2)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (3 * (4 * A + 2)) := by
  refine sum_moment (g := ![g₁, g₂, g₃, fun _ => 0]) hA mf (fun i => ?_) fun x => ?_
  · fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · simp
  · refine (h x).trans ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val, abs_zero]
    have a1 := abs_sub (g₁ x + g₂ x) (g₃ x)
    have a2 := abs_add_le (g₁ x) (g₂ x)
    linarith

section Copy

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : Type} [MeasurableSpace T]
  {U : Measure T} [IsProbabilityMeasure U]

/-- The second moments of the currents. -/
def Moment (P : Measure Ω) (Q : Measure S) (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (A : ℝ)
    (t : ℝ) : Prop :=
  (∀ y, eLpNorm (fun p : Ω × S => current (K (t ^ 120) p.1) univ (B p.2) y) 2 (P.prod Q) ≤
    ENNReal.ofReal A) ∧
  ∀ y, eLpNorm (fun p : Ω × S => wcur t y (K (t ^ 120) p.1, B p.2)) 2 (P.prod Q) ≤
    ENNReal.ofReal A

omit [IsProbabilityMeasure Q] in
lemma mq (hB : TwoSidedMotion Q B) :
    Measurable fun q : (ℝ → ℝ → ℝ) × S => ((q.1, B q.2) : Pt) :=
  measurable_fst.prodMk (hB.measurable.comp measurable_snd)

lemma copy_norm (hB : TwoSidedMotion Q B) {k : T → ℝ → ℝ → ℝ} {k' : Ω → ℝ → ℝ → ℝ}
    (law : IdentDistrib k k' U P) {f : Pt → ℝ} (mf : Measurable f) :
    eLpNorm (fun p : T × S => f (k p.1, B p.2)) 2 (U.prod Q) =
      eLpNorm (fun p : Ω × S => f (k' p.1, B p.2)) 2 (P.prod Q) :=
  transfer_norm law (F := fun q => f (q.1, B q.2)) (mf.comp (mq hB))

omit [IsProbabilityMeasure P] in
lemma copy_meas (hB : TwoSidedMotion Q B) {k : T → ℝ → ℝ → ℝ} {k' : Ω → ℝ → ℝ → ℝ}
    (law : IdentDistrib k k' U P) {f : Pt → ℝ} (mf : Measurable f) :
    AEMeasurable (fun p : T × S => f (k p.1, B p.2)) (U.prod Q) :=
  mf.comp_aemeasurable (pt_meas hB law.aemeasurable_fst)

lemma block_norm (hB : TwoSidedMotion Q B) {t A : ℝ} (ht : t ∈ Small)
    (hA : 2 * Real.exp 8 ≤ A) (a : ℝ) :
    eLpNorm (fun p : T × S => B p.2 (a + t ^ 76) - B p.2 a) 2 (U.prod Q) ≤ ENNReal.ofReal A := by
  have d0 : 0 < t ^ 76 := pow_pos ht.1 _
  have d1 : t ^ 76 ≤ 1 := pow_le_one₀ ht.1.le (small_le ht)
  rw [snd_norm (f := fun σ => B σ (a + t ^ 76) - B σ a)
    ((value_measurable hB _).sub (value_measurable hB _))]
  exact (increment_moment hB (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal hA)

/-- The output on rational sites, at a site. -/
def outp (y : ℝ) (q : Pt) : ℝ := ratOutput q.1 univ q.2 y

lemma outp_meas (y : ℝ) : Measurable (outp y) :=
  rat_measurable measurable_fst measurable_snd univ y

/-- The two increments from the full output. -/
def fullPair (t a : ℝ) (q : Pt) : ℝ × ℝ :=
  (outp (a + t ^ 76) q - outp a q, outp (a + 2 * t ^ 76) q - outp a q)

lemma fullPair_meas (t a : ℝ) : Measurable (fullPair t a) :=
  ((outp_meas _).sub (outp_meas _)).prodMk ((outp_meas _).sub (outp_meas _))

/-- The two increments from three copies. -/
def copyPair (t a : ℝ) (q₀ q₁ q₂ : Pt) : ℝ × ℝ :=
  (lft t a q₀ + rgt t (a + t ^ 76) q₁,
    lft t a q₀ + (q₁.2 (a + 2 * t ^ 76 - half t) - q₁.2 (a + t ^ 76 - half t)) +
      rgt t (a + 2 * t ^ 76) q₂)

lemma full_side (hB : TwoSidedMotion Q B) {t A : ℝ} (ht : t ∈ Small) (hA : 2 * Real.exp 8 ≤ A)
    (mom : Moment P Q K B A t) {k : T → ℝ → ℝ → ℝ} (law : IdentDistrib k (K (t ^ 120)) U P)
    (a : ℝ) {ψ : ℝ × ℝ → ℂ} (mψ : Measurable ψ) (bψ : ∀ x y, ‖ψ (x, y)‖ ≤ 3 * (|x| + 2)) :
    eLpNorm (fun p : T × S => ψ (fullPair t a (k p.1, B p.2))) 2 (U.prod Q) ≤
      ENNReal.ofReal (3 * (4 * A + 2)) := by
  have c (y : ℝ) := (copy_norm (Q := Q) hB law (window_measurable univ y)).trans_le (mom.1 y)
  refine three_moment (by have := Real.exp_pos 8; linarith)
    ((mψ.comp (fullPair_meas t a)).comp_aemeasurable
      (pt_meas hB law.aemeasurable_fst)).aestronglyMeasurable
    (block_norm hB ht hA a) (c (a + t ^ 76)) (c a) fun p => ?_
  refine (bψ _ _).trans_eq ?_
  congr 3
  unfold outp current
  ring

lemma copy_side (hB : TwoSidedMotion Q B) {t A : ℝ} (ht : t ∈ Small) (hA : 2 * Real.exp 8 ≤ A)
    (mom : Moment P Q K B A t) {k₀ k₁ k₂ : T → ℝ → ℝ → ℝ}
    (l₀ : IdentDistrib k₀ (K (t ^ 120)) U P) (l₁ : IdentDistrib k₁ (K (t ^ 120)) U P)
    (l₂ : IdentDistrib k₂ (K (t ^ 120)) U P) (a : ℝ) {ψ : ℝ × ℝ → ℂ} (mψ : Measurable ψ)
    (bψ : ∀ x y, ‖ψ (x, y)‖ ≤ 3 * (|x| + 2)) :
    eLpNorm (fun p : T × S => ψ (copyPair t a (k₀ p.1, B p.2) (k₁ p.1, B p.2) (k₂ p.1, B p.2)))
      2 (U.prod Q) ≤ ENNReal.ofReal (3 * (4 * A + 2)) := by
  have m0 := copy_meas (Q := Q) hB l₀ (lft_meas t a)
  have m1 := copy_meas (Q := Q) hB l₁ (rgt_meas t (a + t ^ 76))
  have m2 := copy_meas (Q := Q) hB l₂ (rgt_meas t (a + 2 * t ^ 76))
  have m3 := copy_meas (Q := Q) hB l₁
    ((value_meas (a + 2 * t ^ 76 - half t)).sub (value_meas (a + t ^ 76 - half t)))
  refine three_moment (by have := Real.exp_pos 8; linarith)
    (mψ.comp_aemeasurable ((m0.add m1).prodMk ((m0.add m3).add m2))).aestronglyMeasurable
    (block_norm hB ht hA a)
    ((copy_norm hB l₁ (wcur_meas t (a + t ^ 76))).trans_le (mom.2 (a + t ^ 76)))
    ((copy_norm hB l₀ (wcur_meas t a)).trans_le (mom.2 a)) fun p => ?_
  refine (bψ _ _).trans_eq ?_
  congr 3
  unfold lft rgt
  ring

lemma pair_eq {t a : ℝ} {q₀ q₁ q₂ q : Pt} (h₀ : q₀.2 = q.2) (h₁ : q₁.2 = q.2) (h₂ : q₂.2 = q.2)
    (e₀ : outp a q = ratOutput q₀.1 (Icc (a - half t) (a + half t)) q.2 a)
    (e₁ : outp (a + t ^ 76) q =
      ratOutput q₁.1 (Icc (a + t ^ 76 - half t) (a + t ^ 76 + half t)) q.2 (a + t ^ 76))
    (e₂ : outp (a + 2 * t ^ 76) q = ratOutput q₂.1
      (Icc (a + 2 * t ^ 76 - half t) (a + 2 * t ^ 76 + half t)) q.2 (a + 2 * t ^ 76)) :
    fullPair t a q = copyPair t a q₀ q₁ q₂ := by
  unfold fullPair copyPair lft rgt wcur current
  rw [e₀, e₁, e₂, h₀, h₁, h₂]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

end Copy

/-- **The two cells with three copies.** -/
theorem cells [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B)
    (ev : ShortEvolution P K Q B) :
    ∃ A C c : ℝ, 0 < A ∧ 0 < C ∧ 0 < c ∧ (∀ t ∈ Small, Moment P Q K B A t) ∧
      ∀ t a : ℝ, t ∈ Small →
      ∃ (T : Type) (_ : MeasurableSpace T) (U : Measure T) (_ : IsProbabilityMeasure U)
        (copy : Fin 3 → T → ℝ → ℝ → ℝ), (∀ i τ, Continuous (uncurry (copy i τ))) ∧
        (∀ i, IdentDistrib (copy i) (K (t ^ 120)) U P) ∧ iIndepFun copy U ∧
        ∀ ψ : ℝ × ℝ → ℂ, Measurable ψ → (∀ x y, ‖ψ (x, y)‖ ≤ 3 * (|x| + 2)) →
          ‖∫ σ, ψ (B σ (a + t ^ 76) - B σ a, B σ (a + 2 * t ^ 76) - B σ a) ∂Q -
            ∫ p : T × S, ψ (copyPair t a (copy 0 p.1, B p.2) (copy 1 p.1, B p.2)
              (copy 2 p.1, B p.2)) ∂U.prod Q‖ ≤ 2 * (3 * (4 * A + 2)) * √(bad C c 1 t) := by
  obtain ⟨C, c, hC, hc, H⟩ := scale_coupled hB ev
  obtain ⟨A₀, hA₀, mom⟩ := current_moment hB ev
  have e8 := Real.exp_pos 8
  obtain ⟨A, hA, le1, le2⟩ : ∃ A : ℝ, 0 < A ∧ A₀ ≤ A ∧ 2 * Real.exp 8 ≤ A :=
    ⟨A₀ + 2 * Real.exp 8, by linarith, by linarith, by linarith⟩
  have M : ∀ t ∈ Small, Moment P Q K B A t := fun t ht => by
    have h (y : ℝ) := mom t 0 y ht (by simp)
    simp only [tilt_zero] at h
    exact ⟨fun y => (h y).1.trans (ENNReal.ofReal_le_ofReal le1),
      fun y => ((h y).2 _ _ le_rfl le_rfl).trans (ENNReal.ofReal_le_ofReal le1)⟩
  refine ⟨A, C, c, hA, hC, hc, M, fun t a ht => ?_⟩
  have hl := half_pos ht
  have hd := half_eq t
  obtain ⟨T, mT, U, pU, k, copy, N, cp, small⟩ := H t 0 1 ht (by simp) le_rfl 3
    ![a, a + t ^ 76, a + 2 * t ^ 76] ![a, a + t ^ 76, a + 2 * t ^ 76] le_rfl
    (fun i => ⟨le_rfl, by rw [sub_self]; exact mul_nonneg zero_le_one (pow_pos ht.1 _).le⟩)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
  refine ⟨T, mT, U, pU, copy, cp.copyCont, cp.copyLaw, cp.indep, fun ψ mψ bψ => ?_⟩
  have t2 := transfer_integral (Q := Q) cp.law
    (F := fun q => ψ (fullPair t a (q.1, B q.2))) (mψ.comp ((fullPair_meas t a).comp (mq hB)))
  have t3 := stationary_pair hB ev ht mψ a (a + t ^ 76) (a + 2 * t ^ 76)
  rw [← t3]
  refine le_of_eq_of_le (congrArg (fun z => ‖z - _‖) t2.symm) ?_
  refine integral_change (by positivity) (bad_nonneg hC.le zero_le_one)
    (full_side hB ht le2 (M t ht) cp.law a mψ bψ)
    (copy_side hB ht le2 (M t ht) (cp.copyLaw 0) (cp.copyLaw 1) (cp.copyLaw 2) a mψ bψ) small
    fun p hp => congrArg ψ ?_
  have g (i : Fin 3) := cp.agree p hp i _ ⟨le_rfl, le_rfl⟩
  simp only [tilt_zero] at g
  exact pair_eq rfl rfl rfl (g 0) (g 1) (g 2)

end TetrominoDeposition.Goe.Jump
