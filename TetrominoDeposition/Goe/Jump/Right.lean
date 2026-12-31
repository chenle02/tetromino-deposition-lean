/-
Le Chen. The field of the output on [b,e], read from the window [b-l,e+l] and relative to the
input at b-l. Its value at b, against any bounded functional of its increments, has the mean
exp(-i h p³/3) E[U(increments of the input)], up to every power of t. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.PhaseSol

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The field on [b,e], from the window. -/
def fld (t b e : ℝ) (q : Pt) : Icc b e → ℝ := fun y =>
  ratOutput q.1 (Icc (b - half t) (e + half t)) q.2 y - q.2 (b - half t)

lemma fld_meas (t b e : ℝ) : Measurable (fld t b e) :=
  measurable_pi_iff.2 fun _ => (rat_measurable measurable_fst measurable_snd _ _).sub
    (value_meas _)

lemma fld_local {t : ℝ} (ht : t ∈ Small) {b e : ℝ} (hbe : b ≤ e) :
    Local (b - half t) (e + half t) (fld t b e) := fun k H hk hH => by
  have h := half_pos ht
  ext y
  have m1 : (y : ℝ) ∈ Icc (b - half t) (e + half t) := ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  have c := current_local (by linarith) m1 le_rfl le_rfl k H hk hH
  have i := increment_local (u := b - half t) (v := e + half t) (x := b - half t) (y := y)
    ⟨le_rfl, by linarith⟩ m1 k H hk hH
  simp only [current, fld] at c i ⊢
  linarith

/-- The value at b and the increments, through one functional. -/
def rprod (t p : ℝ) {b e : ℝ} (hbe : b ≤ e) (U : (Icc b e → ℝ) → ℂ) (f : Icc b e → ℝ) : ℂ :=
  wave (half t) p (f ⟨b, left_mem_Icc.2 hbe⟩) * U fun y => f y - f ⟨b, left_mem_Icc.2 hbe⟩

lemma incr_meas {b e : ℝ} (hbe : b ≤ e) :
    Measurable fun (f : Icc b e → ℝ) y => f y - f ⟨b, left_mem_Icc.2 hbe⟩ :=
  measurable_pi_iff.2 fun y => (measurable_pi_apply y).sub (measurable_pi_apply _)

lemma rprod_meas (t p : ℝ) {b e : ℝ} (hbe : b ≤ e) {U : (Icc b e → ℝ) → ℂ} (mU : Measurable U) :
    Measurable (rprod t p hbe U) :=
  ((wave_measurable _ _).comp (measurable_pi_apply _)).mul (mU.comp (incr_meas hbe))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The law of the output increments, for functionals of the increments. -/
theorem stationary_path (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {t : ℝ}
    (ht : t ∈ Small) {Ψ : (ℝ → ℝ) → ℂ} (mΨ : Measurable Ψ)
    (inv : ∀ g c, Ψ (fun y => g y - c) = Ψ g) :
    avg P Q (K (t ^ 120)) B (fun q => Ψ fun y => outp y q) = ∫ σ, Ψ (B σ) ∂Q := by
  have h := ev.stationary (t ^ 120) (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (small_le ht))
  have e := (h.comp mΨ).integral_eq
  simp only [comp_apply] at e
  rw [← e]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have r : (fullOutput (K (t ^ 120) p.1) (B p.2)) = fun y => outp y (K (t ^ 120) p.1, B p.2) := by
    ext y
    exact full_eq_rat (kernel_cont ev ht p.1) (hB.continuous p.2) y
  dsimp only
  rw [inv (fullOutput (K (t ^ 120) p.1) (B p.2)) _, r]

/-- The parameters: t, p, an interval, and a bounded functional. -/
structure RightPar where
  t : ℝ
  p : ℝ
  b : ℝ
  e : ℝ
  U : (Icc b e → ℝ) → ℂ

/-- The range of the parameters; m bounds the length of the interval. -/
def RightRange (m : ℕ) : Set RightPar := {q | q.t ∈ Small ∧ |q.p| ≤ q.t⁻¹ ^ 37 ∧ q.b ≤ q.e ∧
  q.e - q.b ≤ q.t⁻¹ ^ m ∧ Measurable q.U ∧ ∀ f, ‖q.U f‖ ≤ 1}

/-- The mean over the kernel. -/
def rmean (P : Measure Ω) (Q : Measure S) (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ)
    (q : RightPar) : ℂ :=
  open scoped Classical in
  if h : q.b ≤ q.e then
    avg P Q (K (q.t ^ 120)) B fun x => rprod q.t q.p h q.U (fld q.t q.b q.e x) else 0

/-- The mean over the input. -/
def imean (Q : Measure S) (B : S → ℝ → ℝ) (q : RightPar) : ℂ :=
  ∫ σ, q.U (fun y => B σ y - B σ q.b) ∂Q

/-- The input factorizes over [a,b] and [b,e]. -/
lemma input_factor (hB : TwoSidedMotion Q B) {a b e p : ℝ} (hab : a ≤ b) (hbe : b ≤ e)
    {U : (Icc b e → ℝ) → ℂ} (mU : Measurable U) :
    ∫ σ, wave (b - a) p (B σ b - B σ a) * U (fun y => B σ y - B σ b) ∂Q =
      ∫ σ, U (fun y => B σ y - B σ b) ∂Q := by
  have ind := cut_independent hB (u := ![a, b]) (v := ![b, e])
    (by intro i; fin_cases i <;> simpa) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
  have mr : Measurable fun (H : ℝ → ℝ) (y : Icc b e) => H y :=
    measurable_pi_iff.2 fun y => measurable_pi_apply _
  have ind2 := (ind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
    (φ := fun H : ℝ → ℝ => wave (b - a) p (H b)) (ψ := fun H : ℝ → ℝ => U fun y => H y)
    ((wave_measurable _ _).comp (measurable_pi_apply _)) (mU.comp mr)
  have c1 (σ : S) : cut a b (B σ) b = B σ b - B σ a := cut_on _ (right_mem_Icc.2 hab)
  have c2 (σ : S) : (fun y : Icc b e => cut b e (B σ) y) = fun y : Icc b e => B σ y - B σ b :=
    funext fun y => cut_on _ y.2
  simp only [comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, c1, c2] at ind2
  have mU' : Measurable fun σ => U (fun y : Icc b e => B σ y - B σ b) :=
    mU.comp (measurable_pi_iff.2 fun y => (value_measurable hB _).sub (value_measurable hB _))
  rw [ind2.integral_fun_mul_eq_mul_integral
    ((wave_measurable _ _).comp
      ((value_measurable hB b).sub (value_measurable hB a))).aestronglyMeasurable
    mU'.aestronglyMeasurable, wave_mean hB hab, one_mul]

/-- The product of the phase and the mean over the kernel. -/
theorem right_identity (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) (m : ℕ) :
    Negl (RightRange m) RightPar.t fun q =>
      imean Q B q - phase P Q K B q.t q.p (q.b - q.t ^ 76) * rmean P Q K B q := by
  obtain ⟨C, c, hC, hc, H⟩ := scale_coupled hB ev
  have un : Unit01 (RightRange m) RightPar.t := fun q hq => ⟨hq.1.1, small_le hq.1⟩
  refine Negl.of_bound (r := fun q => 2 * 3 * √(bad C c (q.t⁻¹ ^ (m + 80)) q.t))
    (Negl.poly_mul un (poly_const _) ((bad_negl un (poly_inv un _) hc).sqrt un)) ?_
  rintro ⟨t, p, b, e, U⟩ ⟨ht, hp, hbe, hm, mU, bU⟩
  dsimp only at ht hp hbe hm mU bU ⊢
  have h := half_pos ht
  have d := half_eq t
  have t0 := ht.1
  have i1 : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 (small_le ht)
  have len : e - b ≤ t⁻¹ ^ (m + 80) * t ^ 80 := by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ t0.ne', one_pow, mul_one]
    exact hm
  obtain ⟨T, mT, W, pW, k, copy, N, cp, small⟩ := H t 0 (t⁻¹ ^ (m + 80)) ht (by simp)
    (one_le_pow₀ i1) 2 ![b - t ^ 76, b] ![b - t ^ 76, e] (by norm_num)
    (by
      intro i
      fin_cases i
      · exact ⟨le_rfl, by simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_self]; positivity⟩
      · exact ⟨hbe, len⟩)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      linarith)
  have mr (H : Pt → ℝ → ℝ) (hH : ∀ y, Measurable fun q => H q y) :
      Measurable fun q => U fun y : Icc b e => H q y - H q b :=
    mU.comp (measurable_pi_iff.2 fun y => (hH _).sub (hH _))
  let Ψ : (ℝ → ℝ) → ℂ := fun g => wave (t ^ 76) p (g b - g (b - t ^ 76)) *
    U fun y : Icc b e => g y - g b
  have mΨ : Measurable Ψ :=
    ((wave_measurable _ _).comp
      ((measurable_pi_apply b).sub (measurable_pi_apply (b - t ^ 76)))).mul
      (mU.comp (measurable_pi_iff.2 fun y =>
        (measurable_pi_apply (y : ℝ)).sub (measurable_pi_apply b)))
  have bΨ (x : ℝ) (f : Icc b e → ℝ) : ‖wave (t ^ 76) p x * U f‖ ≤ 3 := by
    rw [norm_mul]
    exact (mul_le_mul (wave_bound ht hp (by linarith) x) (bU f) (norm_nonneg _)
      (by norm_num)).trans_eq (mul_one _)
  have s1 : imean Q B ⟨t, p, b, e, U⟩ = ∫ x : T × S, Ψ (fun y => outp y (k x.1, B x.2))
      ∂W.prod Q := by
    have a1 := stationary_path hB ev ht mΨ fun g c => by simp only [Ψ, sub_sub_sub_cancel_right]
    have a2 := input_factor hB (a := b - t ^ 76) (p := p) (by linarith) hbe mU
    rw [show b - (b - t ^ 76) = t ^ 76 by ring] at a2
    have a3 := transfer_integral (Q := Q) cp.law
      (F := fun q => Ψ fun y => outp y (q.1, B q.2))
      (mΨ.comp (measurable_pi_iff.2 fun y => (outp_meas y).comp (mq hB)))
    exact a2.symm.trans (a1.symm.trans a3.symm)
  let F₁ : Pt → ℂ := fun q => wave (t ^ 76 - half t) p (lft t (b - t ^ 76) q)
  let F₂ : Pt → ℂ := fun q => rprod t p hbe U (fld t b e q)
  have mF₁ : Measurable F₁ := (wave_measurable _ _).comp (lft_meas t _)
  have mF₂ : Measurable F₂ := (rprod_meas t p hbe mU).comp (fld_meas t b e)
  have x1 : b - t ^ 76 + t ^ 76 - half t = b - half t := by ring
  have l₁ : Local (b - t ^ 76 - half t) (b - half t) F₁ := by
    have := (lft_local ht (b - t ^ 76)).map (wave (t ^ 76 - half t) p)
    rwa [x1] at this
  have l₂ : Local (b - half t) (e + half t) F₂ := (fld_local ht hbe).map _
  have s2 := product_two hB (kernel_cont ev ht) cp.copyCont cp.copyLaw cp.indep
    (by linarith) (by linarith) mF₁ mF₂ l₁ l₂
  have s3 : rmean P Q K B ⟨t, p, b, e, U⟩ = avg P Q (K (t ^ 120)) B F₂ := by
    simp only [rmean, dite_eq_left hbe, F₂]
  rw [s1, s3]
  change ‖_ - avg P Q (K (t ^ 120)) B F₁ * _‖ ≤ _
  rw [← s2]
  have mk := pt_meas (Q := Q) hB cp.law.aemeasurable_fst
  have mc (i : Fin 2) := pt_meas (Q := Q) hB (cp.copyLaw i).aemeasurable_fst
  have b2 (q q' : Pt) : ‖F₁ q * F₂ q'‖ ≤ 3 := by
    have w := wave_add (t ^ 76 - half t) (half t) p (lft t (b - t ^ 76) q)
      (fld t b e q' ⟨b, left_mem_Icc.2 hbe⟩)
    simp only [F₁, F₂, rprod]
    rw [← mul_assoc, ← w, sub_add_cancel]
    exact bΨ _ _
  refine integral_change (by norm_num) (bad_nonneg hC.le (by positivity))
    (bounded_moment le_rfl ((mΨ.comp (measurable_pi_iff.2 fun y => outp_meas y)).comp_aemeasurable
      mk).aestronglyMeasurable fun x => bΨ _ _)
    (bounded_moment le_rfl ((mF₁.comp_aemeasurable (mc 0)).mul
      (mF₂.comp_aemeasurable (mc 1))).aestronglyMeasurable fun x => b2 _ _) small fun x hx => ?_
  have g0 := cp.agree x hx 0 (b - t ^ 76) ⟨le_rfl, le_rfl⟩
  have g1 (y : ℝ) (hy : y ∈ Icc b e) := cp.agree x hx 1 y hy
  simp only [tilt_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at g0 g1
  have w := wave_add (t ^ 76 - half t) (half t) p (lft t (b - t ^ 76) (copy 0 x.1, B x.2))
      (fld t b e (copy 1 x.1, B x.2) ⟨b, left_mem_Icc.2 hbe⟩)
  simp only [F₁, F₂, rprod]
  rw [← mul_assoc, ← w, sub_add_cancel]
  simp only [Ψ, outp]
  congr 1
  · rw [g0, g1 b ⟨le_rfl, hbe⟩]
    congr 1
    simp only [lft, wcur, current, fld, x1]
    ring
  · congr 1
    ext y
    rw [g1 y y.2, g1 b ⟨le_rfl, hbe⟩]
    simp only [fld]
    ring

/-- **The mean of the right profile does not depend on the kernel.** -/
theorem right_mean (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) (m : ℕ) :
    Negl (RightRange m) RightPar.t fun q => rmean P Q K B q -
      Complex.exp (-(Complex.I * (q.t ^ 120 * q.p ^ 3 / 3 : ℝ))) * imean Q B q := by
  have un : Unit01 (RightRange m) RightPar.t := fun q hq => ⟨hq.1.1, small_le hq.1⟩
  have n1 := right_identity hB ev m
  have n2 := (phase_solution hB ev).comp (D' := RightRange m)
    (fun q : RightPar => (q.t, q.p, q.b - q.t ^ 76)) fun q hq => ⟨hq.1, hq.2.1⟩
  have pe : Poly (RightRange m) RightPar.t fun q =>
      Complex.exp (-(Complex.I * (q.t ^ 120 * q.p ^ 3 / 3 : ℝ))) :=
    (poly_const (1 : ℝ)).of_bound fun q _ => le_of_eq (by
      rw [show -(Complex.I * (q.t ^ 120 * q.p ^ 3 / 3 : ℝ)) =
        ((-(q.t ^ 120 * q.p ^ 3 / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have pr : Poly (RightRange m) RightPar.t (rmean P Q K B) :=
    (poly_const (3 : ℝ)).of_bound fun q hq => by
      obtain ⟨ht, hp, hbe, -, -, bU⟩ := hq
      have h := half_pos ht
      have d := half_eq q.t
      have := norm_integral_le_of_norm_le_const (μ := P.prod Q) (C := 3)
        (f := fun x : Ω × S => rprod q.t q.p hbe q.U
          (fld q.t q.b q.e (K (q.t ^ 120) x.1, B x.2))) (.of_forall fun x => by
          rw [rprod, norm_mul]
          exact (mul_le_mul (wave_bound ht hp (by linarith) _) (bU _) (norm_nonneg _)
            (by norm_num)).trans_eq (mul_one _))
      rw [rmean, dite_eq_left hbe]
      simpa [avg] using this
  refine (Negl.poly_mul un pe ((Negl.mul_poly un n2 pr).add n1).neg).congr fun q _ => ?_
  have c : Complex.exp (-(Complex.I * (q.t ^ 120 * q.p ^ 3 / 3 : ℝ))) *
      Complex.exp (Complex.I * (q.t ^ 120 * q.p ^ 3 / 3 : ℝ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  simp only [comp_apply]
  linear_combination (-rmean P Q K B q) * c

end TetrominoDeposition.Goe.Jump
