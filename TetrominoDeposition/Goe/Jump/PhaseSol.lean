/-
Le Chen. The solution of the equation of the phase: the mean of the normalized wave of the
left part is exp(i h p³/3) up to every power of t, for |p| ≤ t^(-37), uniformly over the site.
Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.PhaseEq
import TetrominoDeposition.Goe.Jump.Extrapolate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The parameters (t, p, a). -/
def FreqRange : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Small ∧ |q.2.1| ≤ q.1⁻¹ ^ 37}

lemma freq_unit : Unit01 FreqRange (fun q => q.1) := fun _ hq => ⟨hq.1.1, small_le hq.1⟩

lemma freq_poly : Poly FreqRange (fun q => q.1) fun q => q.2.1 :=
  ⟨1, 37, zero_le_one, fun _ hq => by rw [one_mul]; exact hq.2⟩

lemma phase_bound {t p : ℝ} (ht : t ∈ Small) (hp : |p| ≤ t⁻¹ ^ 37) (a : ℝ) :
    ‖phase P Q K B t p a‖ ≤ 3 := by
  have h := half_pos ht
  have e := half_eq t
  have := norm_integral_le_of_norm_le_const (μ := P.prod Q)
    (f := fun p' : Ω × S => wave (t ^ 76 - half t) p (lft t a (K (t ^ 120) p'.1, B p'.2)))
    (C := 3) (.of_forall fun p' => wave_bound ht hp (by linarith) _)
  simpa [phase, avg] using this

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma integral_abs_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal A) :
    Integrable (fun x => |f x|) μ ∧ ∫ x, |f x| ∂μ ≤ A := by
  have o : eLpNorm (fun _ : X => (1 : ℝ)) 2 μ ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ)]
    simp
  simpa using integral_mul_le hA zero_le_one h o

lemma dphase_bound (hB : TwoSidedMotion Q B) {A t p : ℝ} (hA : 2 * Real.exp 8 ≤ A)
    (ht : t ∈ Small) (M : Moment P Q K B A t) (hp : |p| ≤ t⁻¹ ^ 37) (a : ℝ) :
    ‖dphase P Q K B t p a‖ ≤ 3 * (3 * A + 2) := by
  have h := half_pos ht
  have e := half_eq t
  have A0 : 0 ≤ A := (by positivity : (0 : ℝ) ≤ 2 * Real.exp 8).trans hA
  have d1 : t ^ 76 ≤ 1 := pow_le_one₀ ht.1.le (small_le ht)
  have m1 : eLpNorm (fun p' : Ω × S => B p'.2 (a + t ^ 76 - half t) - B p'.2 a) 2 (P.prod Q) ≤
      ENNReal.ofReal A := by
    rw [snd_norm (f := fun σ => B σ (a + t ^ 76 - half t) - B σ a)
      ((value_measurable hB _).sub (value_measurable hB _))]
    exact (increment_moment hB (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal hA)
  obtain ⟨i1, j1⟩ := integral_abs_le A0 m1
  obtain ⟨i2, j2⟩ := integral_abs_le A0 (M.2 a)
  have b := norm_integral_le_of_norm_le (μ := P.prod Q)
    (f := fun p' : Ω × S => dwave (t ^ 76 - half t) p (lft t a (K (t ^ 120) p'.1, B p'.2)))
    (((i1.add i2).add (integrable_const 2)).const_mul 3) (.of_forall fun p' => by
      refine (factor_bound ht hp (v := t ^ 76 - half t) (v' := t ^ 76 - half t) (by linarith)
        (by linarith) (by linarith) _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact add_le_add_left (abs_sub _ _) 2)
  refine b.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have s : ∫ p' : Ω × S, (|B p'.2 (a + t ^ 76 - half t) - B p'.2 a| +
      |wcur t a (K (t ^ 120) p'.1, B p'.2)| + 2) ∂P.prod Q =
      ∫ p' : Ω × S, |B p'.2 (a + t ^ 76 - half t) - B p'.2 a| ∂P.prod Q +
      ∫ p' : Ω × S, |wcur t a (K (t ^ 120) p'.1, B p'.2)| ∂P.prod Q + 2 := by
    refine (integral_add (i1.add i2) (integrable_const 2)).trans ?_
    rw [integral_add' i1 i2]
    simp
  refine (le_of_eq s).trans ?_
  linarith

/-- The middle mean. -/
lemma middle_negl (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) :
    Negl FreqRange (fun q => q.1) fun q =>
      middle P Q K B q.1 q.2.1 q.2.2 + (q.1 ^ 120 * q.2.1 ^ 2 : ℝ) := by
  have := (mean_imag hB ev).comp (D' := FreqRange) (fun q : ℝ × ℝ × ℝ =>
    (q.1, q.2.1, q.2.2 + q.1 ^ 76 - half q.1, q.2.2 + q.1 ^ 76)) fun q hq => by
      have h := half_pos hq.1
      have e := half_eq q.1
      exact ⟨hq.1, hq.2, le_rfl, by dsimp only; linarith⟩
  refine Negl.congr this fun q _ => ?_
  simp only [comp_apply]
  unfold middle avg wcur
  rw [show q.2.2 + q.1 ^ 76 - half q.1 + q.1 ^ 76 = q.2.2 + 2 * q.1 ^ 76 - half q.1 by ring]

lemma phase_deriv (hB : TwoSidedMotion Q B) {A t : ℝ} (M : Moment P Q K B A t) (p a : ℝ) :
    HasDerivAt (fun p => phase P Q K B t p a) (dphase P Q K B t p a) p :=
  wave_integral_deriv ((lft_L2 hB M a).integrable one_le_two) _ p

/-- **The equation of the phase.** -/
theorem phase_equation (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) :
    Negl FreqRange (fun q => q.1) fun q => dphase P Q K B q.1 q.2.1 q.2.2 -
      Complex.I * (q.1 ^ 120 * q.2.1 ^ 2 : ℝ) * phase P Q K B q.1 q.2.1 q.2.2 := by
  obtain ⟨A, ρ, hA, nρ, M, H⟩ := phase_identities hB ev
  have un := freq_unit
  have nρ' : Negl FreqRange (fun q => q.1) fun q => ρ q.1 :=
    nρ.comp (D' := FreqRange) (fun q => q.1) fun q hq => hq.1
  set L : ℝ × ℝ × ℝ → ℂ := fun q => phase P Q K B q.1 q.2.1 q.2.2
  set L' : ℝ × ℝ × ℝ → ℂ := fun q => dphase P Q K B q.1 q.2.1 q.2.2
  set R : ℝ × ℝ × ℝ → ℂ := fun q => right P Q K B q.1 q.2.1 (q.2.2 + 2 * q.1 ^ 76)
  set m : ℝ × ℝ × ℝ → ℂ := fun q => middle P Q K B q.1 q.2.1 q.2.2
  have n1 : Negl FreqRange (fun q => q.1) fun q => 1 - L q * R q :=
    nρ'.of_bound fun q hq => (H q.1 q.2.1 q.2.2 hq.1 hq.2).1
  have n2 : Negl FreqRange (fun q => q.1) fun q =>
      L' q * R q + L q * (Complex.I * m q) * R q :=
    nρ'.of_bound fun q hq => (H q.1 q.2.1 q.2.2 hq.1 hq.2).2
  have n3 := middle_negl hB ev
  have pL : Poly FreqRange (fun q => q.1) L :=
    (poly_const (3 : ℝ)).of_bound fun q hq => phase_bound hq.1 hq.2 _
  have pL' : Poly FreqRange (fun q => q.1) L' :=
    (poly_const (3 * (3 * max A (2 * Real.exp 8) + 2))).of_bound fun q hq =>
      dphase_bound hB (le_max_right _ _) hq.1
        ⟨fun y => ((M _ hq.1).1 y).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
          fun y => ((M _ hq.1).2 y).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩ hq.2 _
  have pt : Poly FreqRange (fun q => q.1) fun q => q.1 ^ 120 :=
    (poly_const (1 : ℝ)).of_bound fun q hq => by
      rw [Real.norm_of_nonneg (pow_pos hq.1.1 _).le]
      exact pow_le_one₀ hq.1.1.le (small_le hq.1)
  have pc : Poly FreqRange (fun q => q.1) fun q => ((q.1 ^ 120 * q.2.1 ^ 2 : ℝ) : ℂ) :=
    (pt.mul un (freq_poly.pow un 2)).of_le fun q _ => (Complex.norm_real _).le
  have pm : Poly FreqRange (fun q => q.1) m :=
    (n3.poly.sub un pc).of_le fun q _ => by simp [m]
  have pI := poly_const (D := FreqRange) (t := fun q => q.1) Complex.I
  have final := ((Negl.poly_mul un pL n2).add (Negl.poly_mul un
    (pL'.add un (pI.mul un (pm.mul un pL))) n1)).sub
      (Negl.poly_mul un (pI.mul un pL) n3)
  refine final.congr fun q _ => ?_
  simp only [L, L', m, R]
  push_cast
  ring

/-- **The phase.** -/
theorem phase_solution (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) :
    Negl FreqRange (fun q => q.1) fun q => phase P Q K B q.1 q.2.1 q.2.2 -
      Complex.exp (Complex.I * (q.1 ^ 120 * q.2.1 ^ 3 / 3 : ℝ)) := by
  obtain ⟨A, -, -, -, M, -⟩ := phase_identities hB ev
  intro N
  obtain ⟨C, hC, H⟩ := phase_equation hB ev (N + 37)
  refine ⟨C, hC, ?_⟩
  rintro ⟨t, p, a⟩ ⟨ht, hp⟩
  dsimp only at ht hp ⊢
  have t0 := ht.1
  set c : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (t ^ 120 * s ^ 3 / 3 : ℝ)))
  have nc (s : ℝ) : ‖c s‖ = 1 := by
    have : c s = Complex.exp ((-(t ^ 120 * s ^ 3 / 3) : ℝ) * Complex.I) := by
      simp only [c]
      push_cast
      ring_nf
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have dc (s : ℝ) : HasDerivAt c (c s * -(Complex.I * (t ^ 120 * s ^ 2 : ℝ))) s := by
    have h1 : HasDerivAt (fun s : ℝ => t ^ 120 * s ^ 3 / 3) (t ^ 120 * s ^ 2) s := by
      have := ((hasDerivAt_pow 3 s).const_mul (t ^ 120)).div_const 3
      convert this using 1
      push_cast
      ring
    exact ((h1.ofReal_comp.const_mul Complex.I).fun_neg).cexp
  have dg (s : ℝ) : HasDerivAt (fun s => phase P Q K B t s a * c s)
      ((dphase P Q K B t s a - Complex.I * (t ^ 120 * s ^ 2 : ℝ) * phase P Q K B t s a) * c s)
      s := by
    have := (phase_deriv hB (M t ht) s a).fun_mul (dc s)
    convert this using 1
    ring
  have mv := (convex_Icc (-(t⁻¹ ^ 37)) (t⁻¹ ^ 37)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => phase P Q K B t s a * c s) (C := C * t ^ (N + 37)) (x := 0) (y := p)
    (fun s _ => (dg s).hasDerivWithinAt) (fun s hs => by
      rw [norm_mul, nc, mul_one]
      exact H (t, s, a) ⟨ht, abs_le.2 hs⟩)
    ⟨by have := inv_pos.2 t0; simp only [Left.neg_nonpos_iff]; positivity,
      by have := inv_pos.2 t0; positivity⟩ (abs_le.1 hp)
  have g0 : phase P Q K B t 0 a * c 0 = 1 := by
    have : phase P Q K B t 0 a = 1 := by simp [phase, avg, wave]
    rw [this]
    simp [c]
  simp only [g0, sub_zero, Real.norm_eq_abs] at mv
  have cc : Complex.exp (Complex.I * (t ^ 120 * p ^ 3 / 3 : ℝ)) * c p = 1 := by
    simp only [c]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc _ = ‖(phase P Q K B t p a -
        Complex.exp (Complex.I * (t ^ 120 * p ^ 3 / 3 : ℝ))) * c p‖ := by
        rw [norm_mul, nc, mul_one]
    _ = ‖phase P Q K B t p a * c p - 1‖ := by rw [sub_mul, cc]
    _ ≤ C * t ^ (N + 37) * |p| := mv
    _ ≤ C * t ^ (N + 37) * t⁻¹ ^ 37 := by gcongr
    _ = C * t ^ N := by rw [pow_add, inv_pow]; field_simp

end TetrominoDeposition.Goe.Jump
