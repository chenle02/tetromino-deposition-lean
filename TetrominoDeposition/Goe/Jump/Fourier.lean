/-
Le Chen. The normalized exponential exp(ipX + p² v), its derivative in p under the
expectation, and its values for increments of the two-sided motion. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Blocks
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

/-- exp(ipx + p² v). -/
def wave (v p x : ℝ) : ℂ := Complex.exp (Complex.I * p * x + (p ^ 2 * v : ℝ))

/-- The derivative of the wave in p. -/
def dwave (v p x : ℝ) : ℂ := (Complex.I * x + (2 * p * v : ℝ)) * wave v p x

lemma wave_norm (v p x : ℝ) : ‖wave v p x‖ = Real.exp (p ^ 2 * v) := by
  rw [wave, Complex.norm_exp]
  congr 1
  rw [Complex.add_re, Complex.ofReal_re]
  simp

lemma wave_add (v v' p x x' : ℝ) : wave (v + v') p (x + x') = wave v p x * wave v' p x' := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_measurable (v p : ℝ) : Measurable (wave v p) := by unfold wave; fun_prop

lemma dwave_measurable (v p : ℝ) : Measurable (dwave v p) := by
  unfold dwave wave; fun_prop

lemma dwave_norm (v p x : ℝ) :
    ‖dwave v p x‖ ≤ (|x| + |2 * p * v|) * Real.exp (p ^ 2 * v) := by
  rw [dwave, norm_mul, wave_norm]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

lemma wave_deriv (v p x : ℝ) : HasDerivAt (fun p => wave v p x) (dwave v p x) p := by
  have h1 : HasDerivAt (fun p : ℝ => (p : ℂ)) 1 p := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun p : ℝ => Complex.I * p * x + (p ^ 2 * v : ℝ))
      (Complex.I * x + (2 * p * v : ℝ)) p := by
    have h3 : HasDerivAt (fun p : ℝ => ((p ^ 2 * v : ℝ) : ℂ)) ((2 * p * v : ℝ) : ℂ) p := by
      have : HasDerivAt (fun p : ℝ => p ^ 2 * v) (2 * p * v) p := by
        simpa using (hasDerivAt_pow 2 p).mul_const v
      exact this.ofReal_comp
    have h4 := ((h1.const_mul Complex.I).mul_const (x : ℂ)).fun_add h3
    rwa [mul_one] at h4
  have := h2.cexp
  rwa [mul_comm] at this

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {B : S → ℝ → ℝ}

lemma wave_integrable [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (v p : ℝ) :
    Integrable (fun ω => wave v p (X ω)) P :=
  (integrable_const (Real.exp (p ^ 2 * v))).mono'
    ((wave_measurable v p).comp_aemeasurable hX).aestronglyMeasurable
    (.of_forall fun _ => (wave_norm v p _).le)

/-- The derivative under the expectation. -/
theorem wave_integral_deriv [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (v p : ℝ) :
    HasDerivAt (fun p => ∫ ω, wave v p (X ω) ∂P) (∫ ω, dwave v p (X ω) ∂P) p := by
  have mX := hX.aestronglyMeasurable.aemeasurable
  let b : Ω → ℝ := fun ω => (|X ω| + 2 * (|p| + 1) * |v|) * Real.exp ((|p| + 1) ^ 2 * |v|)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun p ω => wave v p (X ω))
    (F' := fun p ω => dwave v p (X ω)) (bound := b) (Metric.ball_mem_nhds p one_pos)
    (.of_forall fun q => (wave_integrable mX v q).aestronglyMeasurable) (wave_integrable mX v p)
    ((dwave_measurable v p).comp_aemeasurable mX).aestronglyMeasurable
    (.of_forall fun ω q hq => ?_) ((hX.abs.add (integrable_const _)).mul_const _)
    (.of_forall fun ω q _ => wave_deriv v q (X ω))).2
  have q1 : |q| ≤ |p| + 1 := by
    have h1 : |q - p| < 1 := by simpa [Real.dist_eq] using hq
    have h2 := abs_sub_abs_le_abs_sub q p
    linarith
  refine (dwave_norm v q _).trans ?_
  have h1 : |2 * q * v| ≤ 2 * (|p| + 1) * |v| := by
    rw [abs_mul, abs_mul, abs_two]; gcongr
  have h2 : q ^ 2 * v ≤ (|p| + 1) ^ 2 * |v| := by
    rw [← sq_abs q]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) q1 2) (le_abs_self v)
      |> fun f => by
        rcases le_total 0 v with hv | hv
        · exact f hv (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv).trans (by positivity)
  change _ ≤ (|X ω| + 2 * (|p| + 1) * |v|) * Real.exp ((|p| + 1) ^ 2 * |v|)
  gcongr

lemma increment_integrable [IsFiniteMeasure Q] (hB : TwoSidedMotion Q B) (x y : ℝ) :
    Integrable (fun σ => B σ y - B σ x) Q :=
  ((value_memLp hB y).sub (value_memLp hB x)).integrable one_le_two

/-- The normalized wave of an increment has mean one. -/
theorem wave_mean (hB : TwoSidedMotion Q B) {x y : ℝ} (hxy : x ≤ y) (p : ℝ) :
    ∫ σ, wave (y - x) p (B σ y - B σ x) ∂Q = 1 := by
  have h := increment_law hB x y
  have c := charFun_gaussianReal (μ := 0) (v := 2 * (|y - x|).toNNReal) p
  rw [charFun_apply_real, ← h.map_eq, integral_map h.aemeasurable (by fun_prop)] at c
  have e : ∀ σ, wave (y - x) p (B σ y - B σ x) =
      Complex.exp ((p ^ 2 * (y - x) : ℝ) : ℂ) *
        Complex.exp (p * ((B σ y - B σ x : ℝ) : ℂ) * Complex.I) := fun σ => by
    rw [wave, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, c, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  rw [abs_of_nonneg (sub_nonneg.2 hxy)]
  have : (((2 * (y - x).toNNReal : ℝ≥0) : ℝ) : ℂ) = 2 * ((y - x : ℝ) : ℂ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hxy)]
    push_cast
    rfl
  push_cast at this ⊢
  rw [this]
  ring

theorem dwave_mean [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B) {x y : ℝ} (hxy : x ≤ y)
    (p : ℝ) : ∫ σ, dwave (y - x) p (B σ y - B σ x) ∂Q = 0 := by
  have h := wave_integral_deriv (increment_integrable hB x y) (y - x) p
  simp_rw [wave_mean hB hxy] at h
  exact h.unique (hasDerivAt_const p (1 : ℂ))

/-- The wave of the increment on [x,z] with the derivative factor of the part on [x,y]. -/
theorem half_mean [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B) {x y z : ℝ} (hxy : x ≤ y)
    (hyz : y ≤ z) (p : ℝ) :
    ∫ σ, (Complex.I * (B σ y - B σ x : ℝ) + (2 * p * (y - x) : ℝ)) *
      wave (z - x) p (B σ z - B σ x) ∂Q = 0 := by
  have ind := cut_independent hB (u := ![x, y]) (v := ![y, z])
    (by intro i; fin_cases i <;> simpa) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
  have ind2 := (ind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
    (φ := fun H : ℝ → ℝ => dwave (y - x) p (H y)) (ψ := fun H : ℝ → ℝ => wave (z - y) p (H z))
    ((dwave_measurable _ _).comp (measurable_pi_apply _))
    ((wave_measurable _ _).comp (measurable_pi_apply _))
  have e (σ : S) : (Complex.I * (B σ y - B σ x : ℝ) + (2 * p * (y - x) : ℝ)) *
      wave (z - x) p (B σ z - B σ x) =
      dwave (y - x) p (B σ y - B σ x) * wave (z - y) p (B σ z - B σ y) := by
    have w := wave_add (y - x) (z - y) p (B σ y - B σ x) (B σ z - B σ y)
    rw [show y - x + (z - y) = z - x by ring,
      show B σ y - B σ x + (B σ z - B σ y) = B σ z - B σ x by ring] at w
    rw [dwave, w, ← mul_assoc]
  simp_rw [e]
  have c1 (σ : S) : cut x y (B σ) y = B σ y - B σ x := cut_on _ (right_mem_Icc.2 hxy)
  have c2 (σ : S) : cut y z (B σ) z = B σ z - B σ y := cut_on _ (right_mem_Icc.2 hyz)
  have ind3 : IndepFun (fun σ => dwave (y - x) p (B σ y - B σ x))
      (fun σ => wave (z - y) p (B σ z - B σ y)) Q := by
    have := ind2
    simp only [comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, c1, c2] at this
    exact this
  have m (x y : ℝ) : Measurable fun σ => B σ y - B σ x :=
    (value_measurable hB y).sub (value_measurable hB x)
  rw [ind3.integral_fun_mul_eq_mul_integral
    ((dwave_measurable _ _).comp (m x y)).aestronglyMeasurable
    ((wave_measurable _ _).comp (m y z)).aestronglyMeasurable, dwave_mean hB hxy, zero_mul]

end TetrominoDeposition.Goe.Jump
