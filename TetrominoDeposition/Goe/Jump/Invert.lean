/-
Le Chen. Gaussian inversion. Two laws of a random path, moved by an independent normal
variable, are close on every event when the means of exp(-ip r) U are close for |p| ≤ T and
every bounded functional U. Here r is the value at one site and U reads the path relative to
that value. Book, Chapter 18.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

/-- The normal density of variance 2v. -/
def dens (v u : ℝ) : ℝ := gaussianPDFReal 0 (2 * v.toNNReal) u

lemma dens_measurable (v : ℝ) : Measurable (dens v) := measurable_gaussianPDFReal _ _

lemma dens_eq {v : ℝ} (hv : 0 < v) (u : ℝ) :
    (dens v u : ℂ) = (2 * Real.pi : ℝ)⁻¹ *
      ∫ p : ℝ, Complex.exp (Complex.I * u * p) * Complex.exp (-(v : ℂ) * p ^ 2) := by
  have hb : 0 < (v : ℂ).re := by simpa using hv
  have e1 : ((Real.pi : ℂ) / v) ^ (1 / 2 : ℂ) = (√(Real.pi / v) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have e2 : Complex.exp (-(u : ℂ) ^ 2 / (4 * v)) = (Real.exp (-u ^ 2 / (4 * v)) : ℝ) := by
    push_cast
    rfl
  rw [fourierIntegral_gaussian hb, e1, e2, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [dens, gaussianPDFReal]
  have c : ((2 * v.toNNReal : ℝ≥0) : ℝ) = 2 * v := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hv.le]
    rfl
  rw [c, sub_zero, show 2 * (2 * v) = 4 * v by ring, ← mul_assoc (2 * Real.pi)⁻¹]
  congr 1
  have p0 := Real.pi_pos
  have s1 : √(2 * Real.pi * (2 * v)) = 2 * (√Real.pi * √v) := by
    rw [show 2 * Real.pi * (2 * v) = 2 ^ 2 * (Real.pi * v) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul p0.le]
  rw [s1, Real.sqrt_div p0.le]
  have a1 := Real.sqrt_pos.2 p0
  have a2 := Real.sqrt_pos.2 hv
  have a3 := Real.mul_self_sqrt p0.le
  field_simp
  nlinarith

variable {X : Type*} [MeasurableSpace X] {μ μ' : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure μ']

/-- exp(-ip r) U, averaged. -/
def twist (μ : Measure X) (r : X → ℝ) (U : X → ℂ) (p : ℝ) : ℂ :=
  ∫ x, Complex.exp (-(Complex.I * p * r x)) * U x ∂μ

lemma twist_norm_factor (p r : ℝ) : ‖Complex.exp (-(Complex.I * p * r))‖ = 1 := by
  rw [show -(Complex.I * p * r) = ((-(p * r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma twist_le {r : X → ℝ} {U : X → ℂ} (bU : ∀ x, ‖U x‖ ≤ 1) (p : ℝ) : ‖twist μ r U p‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x => Complex.exp (-(Complex.I * p * r x)) * U x)
    (.of_forall fun x => by rw [norm_mul, twist_norm_factor, one_mul]; exact bU x)
  simpa [twist] using this

lemma gauss_integrable {v : ℝ} (hv : 0 < v) : Integrable fun p : ℝ => Real.exp (-v * p ^ 2) :=
  integrable_exp_neg_mul_sq hv

/-- The density at x - r as a Fourier integral, averaged. -/
lemma dens_twist {v : ℝ} (hv : 0 < v) {r : X → ℝ} (mr : Measurable r) {U : X → ℂ}
    (mU : Measurable U) (bU : ∀ x, ‖U x‖ ≤ 1) (z : ℝ) :
    Integrable (fun p : ℝ => Complex.exp (Complex.I * z * p) * Complex.exp (-(v : ℂ) * p ^ 2) *
      twist μ r U p) ∧
    ∫ x, (dens v (z - r x) : ℂ) * U x ∂μ = (2 * Real.pi : ℝ)⁻¹ *
      ∫ p : ℝ, Complex.exp (Complex.I * z * p) * Complex.exp (-(v : ℂ) * p ^ 2) *
        twist μ r U p := by
  let f : X × ℝ → ℂ := fun q => Complex.exp (Complex.I * z * q.2) *
    Complex.exp (-(v : ℂ) * q.2 ^ 2) * (Complex.exp (-(Complex.I * q.2 * r q.1)) * U q.1)
  have mf : Measurable f := by
    have a1 : Measurable fun q : X × ℝ => r q.1 := mr.comp measurable_fst
    have a2 : Measurable fun q : X × ℝ => U q.1 := mU.comp measurable_fst
    simp only [f]
    fun_prop
  have nf (q : X × ℝ) : ‖f q‖ ≤ 1 * Real.exp (-v * q.2 ^ 2) := by
    simp only [f]
    rw [norm_mul, norm_mul, norm_mul, twist_norm_factor, one_mul,
      show Complex.I * z * q.2 = ((z * q.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul,
      show -(v : ℂ) * q.2 ^ 2 = ((-v * q.2 ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, mul_comm]
    exact mul_le_mul_of_nonneg_right (bU _) (Real.exp_pos _).le
  have int : Integrable f (μ.prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod (gauss_integrable hv)).mono' mf.aestronglyMeasurable
      (.of_forall nf)
  have pull (p : ℝ) : ∫ x, f (x, p) ∂μ = Complex.exp (Complex.I * z * p) *
      Complex.exp (-(v : ℂ) * p ^ 2) * twist μ r U p := by
    simp only [f, twist]
    rw [integral_const_mul]
  constructor
  · have := int.integral_prod_right
    simpa only [pull] using this
  · have sw := integral_integral_swap (f := fun x p => f (x, p)) int
    simp only [pull] at sw
    rw [← sw, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [dens_eq hv, mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [f]
    have s : Complex.exp (Complex.I * (z - r x : ℝ) * p) =
        Complex.exp (Complex.I * z * p) * Complex.exp (-(Complex.I * p * r x)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [s]
    ring

/-- The bound for one value z. -/
theorem dens_diff {v T δ : ℝ} (hv : 0 < v) (hT : 0 ≤ T) (hδ : 0 ≤ δ) {r : X → ℝ}
    (mr : Measurable r) {U : X → ℂ} (mU : Measurable U) (bU : ∀ x, ‖U x‖ ≤ 1)
    (close : ∀ p : ℝ, |p| ≤ T → ‖twist μ r U p - twist μ' r U p‖ ≤ δ) (z : ℝ) :
    ‖∫ x, (dens v (z - r x) : ℂ) * U x ∂μ - ∫ x, (dens v (z - r x) : ℂ) * U x ∂μ'‖ ≤
      (δ + 2 * Real.exp (-(v / 2 * T ^ 2))) * √(Real.pi / (v / 2)) := by
  obtain ⟨i1, e1⟩ := dens_twist (μ := μ) hv mr mU bU z
  obtain ⟨i2, e2⟩ := dens_twist (μ := μ') hv mr mU bU z
  rw [e1, e2, ← mul_sub, ← integral_sub i1 i2, norm_mul]
  have p1 : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have E0 := Real.exp_pos (-(v / 2 * T ^ 2))
  have hv2 : 0 < v / 2 := by positivity
  have b := norm_integral_le_of_norm_le (μ := (volume : Measure ℝ))
    (f := fun p : ℝ => Complex.exp (Complex.I * z * p) * Complex.exp (-(v : ℂ) * p ^ 2) *
        twist μ r U p - Complex.exp (Complex.I * z * p) * Complex.exp (-(v : ℂ) * p ^ 2) *
        twist μ' r U p)
    ((gauss_integrable hv2).const_mul (δ + 2 * Real.exp (-(v / 2 * T ^ 2))))
    (.of_forall fun p => by
      rw [← mul_sub, norm_mul, norm_mul,
        show Complex.I * z * p = ((z * p : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show -(v : ℂ) * p ^ 2 = ((-v * p ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      have sp : Real.exp (-v * p ^ 2) =
          Real.exp (-(v / 2) * p ^ 2) * Real.exp (-(v / 2) * p ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have G0 := Real.exp_pos (-(v / 2) * p ^ 2)
      have G1 : Real.exp (-(v / 2) * p ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ v / 2 * p ^ 2 := by positivity
        linarith)
      rw [sp, mul_assoc, mul_comm (δ + _)]
      refine mul_le_mul_of_nonneg_left ?_ G0.le
      by_cases hp : |p| ≤ T
      · calc _ ≤ 1 * δ := mul_le_mul G1 (close p hp) (norm_nonneg _) zero_le_one
          _ ≤ _ := by linarith
      · have h2 : ‖twist μ r U p - twist μ' r U p‖ ≤ 2 :=
          (norm_sub_le _ _).trans ((add_le_add (twist_le bU p) (twist_le bU p)).trans_eq
            one_add_one_eq_two)
        have h3 : Real.exp (-(v / 2) * p ^ 2) ≤ Real.exp (-(v / 2 * T ^ 2)) := by
          refine Real.exp_le_exp.2 ?_
          have : T ^ 2 ≤ p ^ 2 := by
            rw [← sq_abs p]
            exact pow_le_pow_left₀ hT (not_le.1 hp).le 2
          nlinarith
        calc _ ≤ Real.exp (-(v / 2 * T ^ 2)) * 2 :=
              mul_le_mul h3 h2 (norm_nonneg _) E0.le
          _ ≤ _ := by linarith)
  rw [integral_const_mul, integral_gaussian] at b
  exact (mul_le_mul p1 b (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-! ### Events of paths -/

variable {ι : Type*} {ν ν' : Measure (ι → ℝ)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

/-- The path moved so that its value at i is x. -/
def recenter (i : ι) (x : ℝ) (f : ι → ℝ) : ι → ℝ := fun j => x + (f j - f i)

lemma recenter_measurable (i : ι) :
    Measurable fun q : ℝ × (ι → ℝ) => recenter i q.1 q.2 :=
  measurable_pi_iff.2 fun j => measurable_fst.add
    (((measurable_pi_apply j).comp measurable_snd).sub
      ((measurable_pi_apply i).comp measurable_snd))

/-- The probability of an event for the path moved by a normal variable. -/
def moved (v : ℝ) (ν : Measure (ι → ℝ)) (E : Set (ι → ℝ)) : ℝ :=
  ((gaussianReal 0 (2 * v.toNNReal)).prod ν).real {q | (fun j => q.1 + q.2 j) ∈ E}

lemma moved_eq {v : ℝ} (hv : 0 < v) (i : ι) {E : Set (ι → ℝ)} (mE : MeasurableSet E) :
    Integrable (fun x : ℝ => ∫ f, (dens v (x - f i) : ℂ) *
      E.indicator (fun _ => (1 : ℂ)) (recenter i x f) ∂ν) ∧
    (moved v ν E : ℂ) = ∫ x : ℝ, ∫ f, (dens v (x - f i) : ℂ) *
      E.indicator (fun _ => (1 : ℂ)) (recenter i x f) ∂ν := by
  set γ := gaussianReal 0 (2 * v.toNNReal)
  have v0 : 2 * v.toNNReal ≠ 0 := mul_ne_zero two_ne_zero (by simpa using hv)
  let k : ℝ × (ι → ℝ) → ℂ := fun q => (dens v (q.1 - q.2 i) : ℂ) *
    E.indicator (fun _ => (1 : ℂ)) (recenter i q.1 q.2)
  have m1 : Measurable (E.indicator fun _ => (1 : ℂ)) := measurable_const.indicator mE
  have mk : Measurable k :=
    (Complex.measurable_ofReal.comp ((dens_measurable v).comp
      (measurable_fst.sub ((measurable_pi_apply i).comp measurable_snd)))).mul
      (m1.comp (recenter_measurable i))
  have b1 (f : ι → ℝ) : ‖E.indicator (fun _ => (1 : ℂ)) f‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans (by simp)
  have dn (u : ℝ) : 0 ≤ dens v u := gaussianPDFReal_nonneg _ _ _
  have di : Integrable (dens v) := integrable_gaussianPDFReal _ _
  have ik : Integrable k ((volume : Measure ℝ).prod ν) := by
    rw [integrable_prod_iff' mk.aestronglyMeasurable]
    have b (f : ι → ℝ) (x : ℝ) : ‖k (x, f)‖ ≤ dens v (x - f i) := by
      simp only [k]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dn _)]
      exact mul_le_of_le_one_right (dn _) (b1 _)
    have j (f : ι → ℝ) : Integrable fun x => k (x, f) :=
      (di.comp_sub_right (f i)).mono' (mk.comp (measurable_id.prodMk measurable_const)
        ).aestronglyMeasurable (.of_forall (b f))
    refine ⟨.of_forall j, (integrable_const (1 : ℝ)).mono'
      (mk.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      (.of_forall fun f => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc _ ≤ ∫ x, dens v (x - f i) := integral_mono (j f).norm (di.comp_sub_right (f i)) (b f)
      _ = 1 := by
        rw [integral_sub_right_eq_self (dens v) (f i)]
        exact integral_gaussianPDFReal_eq_one _ v0
  have ms : MeasurableSet {q : ℝ × (ι → ℝ) | (fun j => q.1 + q.2 j) ∈ E} := by
    refine mE.preimage (f := fun q : ℝ × (ι → ℝ) => fun j => q.1 + q.2 j) ?_
    exact measurable_pi_iff.2 fun j =>
      measurable_fst.add ((measurable_pi_apply j).comp measurable_snd)
  refine ⟨ik.integral_prod_left, ?_⟩
  have c1 : (moved v ν E : ℂ) =
      ∫ q, {q : ℝ × (ι → ℝ) | (fun j => q.1 + q.2 j) ∈ E}.indicator (fun _ => (1 : ℂ)) q
        ∂γ.prod ν := by
    rw [integral_indicator_const _ ms, moved]
    simp [γ]
  have c2 : Integrable ({q : ℝ × (ι → ℝ) | (fun j => q.1 + q.2 j) ∈ E}.indicator
      fun _ => (1 : ℂ)) (γ.prod ν) := (integrable_const _).indicator ms
  rw [c1, integral_prod_symm _ c2, integral_integral_swap (f := fun x f => k (x, f)) ik]
  refine integral_congr_ae (.of_forall fun f => ?_)
  dsimp only
  rw [integral_gaussianReal_eq_integral_smul v0,
    ← integral_sub_right_eq_self (fun x => gaussianPDFReal 0 (2 * v.toNNReal) x • _) (f i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [k, dens, Complex.real_smul]
  have r : recenter i x f = fun j => x - f i + f j := by
    ext j
    simp only [recenter]
    ring
  rw [r]
  rfl

/-- **Inversion.** -/
theorem moved_close {v T δ M : ℝ} (hv : 0 < v) (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (i : ι)
    (close : ∀ U : (ι → ℝ) → ℂ, Measurable U → (∀ f, ‖U f‖ ≤ 1) → ∀ p : ℝ, |p| ≤ T →
      ‖twist ν (fun f => f i) (fun f => U fun j => f j - f i) p -
        twist ν' (fun f => f i) (fun f => U fun j => f j - f i) p‖ ≤ δ)
    {E : Set (ι → ℝ)} (mE : MeasurableSet E) (bE : ∀ f ∈ E, |f i| ≤ M) :
    |moved v ν E - moved v ν' E| ≤
      (δ + 2 * Real.exp (-(v / 2 * T ^ 2))) * √(Real.pi / (v / 2)) * (2 * M) := by
  obtain ⟨i1, e1⟩ := moved_eq (ν := ν) hv i mE
  obtain ⟨i2, e2⟩ := moved_eq (ν := ν') hv i mE
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, e1, e2, ← integral_sub i1 i2]
  set c := (δ + 2 * Real.exp (-(v / 2 * T ^ 2))) * √(Real.pi / (v / 2))
  have m1 : Measurable (E.indicator fun _ => (1 : ℂ)) := measurable_const.indicator mE
  have b1 (f : ι → ℝ) : ‖E.indicator (fun _ => (1 : ℂ)) f‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ _).trans (by simp)
  have b (x : ℝ) : ‖∫ f, (dens v (x - f i) : ℂ) *
        E.indicator (fun _ => (1 : ℂ)) (recenter i x f) ∂ν - ∫ f, (dens v (x - f i) : ℂ) *
        E.indicator (fun _ => (1 : ℂ)) (recenter i x f) ∂ν'‖ ≤
      (Icc (-M) M).indicator (fun _ => c) x := by
    by_cases hx : x ∈ Icc (-M) M
    · rw [indicator_of_mem hx]
      refine dens_diff hv hT hδ (measurable_pi_apply i)
        (m1.comp ((recenter_measurable i).comp (measurable_const.prodMk measurable_id)))
        (fun f => b1 _) (fun p hp => ?_) x
      exact close (fun g => E.indicator (fun _ => (1 : ℂ)) fun j => x + g j)
        (m1.comp (measurable_pi_iff.2 fun j => measurable_const.add (measurable_pi_apply j)))
        (fun f => b1 _) p hp
    · rw [indicator_of_notMem hx]
      have z (f : ι → ℝ) : E.indicator (fun _ => (1 : ℂ)) (recenter i x f) = 0 :=
        indicator_of_notMem (fun h => hx (abs_le.1 (by simpa [recenter] using bE _ h))) _
      simp [z]
  have ic : Integrable ((Icc (-M) M).indicator fun _ : ℝ => c) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine (norm_integral_le_of_norm_le ic (.of_forall b)).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  ring

end TetrominoDeposition.Goe.Jump
