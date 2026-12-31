/-
Le Chen. From real drifts to an imaginary argument. J is square integrable and X is normal of
variance 2v with v = t^76. If E[J exp(wX - v w²)] is close to h w² for real w in [-1/2,1/2],
then the same holds at w = ip for |p| ≤ t^(-37), up to every power of t. Book, Chapter 18.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Polynomial
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

/-! ### Polynomials that are small at fixed nodes -/

lemma eval_norm_le (p : ℂ[X]) {n : ℕ} (hp : p.natDegree ≤ n) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ i ∈ Finset.range (n + 1), ‖p.coeff i‖) * (1 + ‖z‖) ^ n := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h0 := norm_nonneg z
  exact (pow_le_pow_left₀ h0 (by linarith) i).trans
    (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- A node in [-1/2,1/2]. -/
def node (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)

lemma node_pos (j : ℕ) : 0 < node j := by unfold node; positivity

lemma node_le (j : ℕ) : node j ≤ 1 / 2 := by
  unfold node
  exact one_div_le_one_div_of_le two_pos (by linarith [j.cast_nonneg (α := ℝ)])

lemma node_injective : Injective fun j : ℕ => (node j : ℂ) := by
  intro i j h
  have h' : node i = node j := Complex.ofReal_injective h
  unfold node at h'
  have hi : (0 : ℝ) < i + 2 := by positivity
  have hj : (0 : ℝ) < j + 2 := by positivity
  rw [div_eq_div_iff hi.ne' hj.ne'] at h'
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- Interpolation. A polynomial of degree less than n that is at most M at the n nodes is at most
a constant times (1 + |z|)^n M at z. -/
lemma interpolation (n : ℕ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (p : ℂ[X]) (M : ℝ), p.natDegree < n → 0 ≤ M →
    (∀ j < n, ‖p.eval (node j : ℂ)‖ ≤ M) → ∀ z : ℂ, ‖p.eval z‖ ≤ Λ * (1 + ‖z‖) ^ n * M := by
  classical
  let v : ℕ → ℂ := fun j => node j
  let s := Finset.range n
  let b : ℕ → ℂ[X] := fun j =>
    C (∏ i ∈ s.erase j, (v j - v i))⁻¹ * ∏ i ∈ s.erase j, (X - C (v i))
  have card (j : ℕ) (hj : j ∈ s) : (s.erase j).card = n - 1 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_range]
  have deg (j : ℕ) (hj : j ∈ s) : (b j).natDegree ≤ n - 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp [card j hj]
  have self (j : ℕ) : (b j).eval (v j) = 1 := by
    have : ∏ i ∈ s.erase j, (v j - v i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
      sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hi) (node_injective h).symm
    simp [b, eval_prod, inv_mul_cancel₀ this]
  have other (i j : ℕ) (hi : i ∈ s) (hij : i ≠ j) : (b j).eval (v i) = 0 := by
    have : ∏ k ∈ s.erase j, (v i - v k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, hi⟩) (sub_self _)
    simp [b, eval_prod, this]
  refine ⟨∑ j ∈ s, ∑ i ∈ Finset.range (n + 1), ‖(b j).coeff i‖, by positivity,
    fun p M hp hM h z => ?_⟩
  have e : p = ∑ j ∈ s, C (p.eval (v j)) * b j := by
    refine eq_of_natDegree_lt_card_of_eval_eq' p _ (s.image v) (fun x hx => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [eval_finsetSum, Finset.sum_eq_single_of_mem i hi fun j _ hj => by
        rw [eval_mul, other i j hi hj.symm, mul_zero]]
      rw [eval_mul, eval_C, self, mul_one]
    · rw [Finset.card_image_of_injective _ node_injective, Finset.card_range]
      refine max_lt hp (lt_of_le_of_lt ?_ (Nat.sub_lt (by omega) one_pos))
      exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (natDegree_C_mul_le _ _).trans (deg j hj)
  calc ‖p.eval z‖ = ‖∑ j ∈ s, p.eval (v j) * (b j).eval z‖ := by
        conv_lhs => rw [e]
        simp [eval_finsetSum]
    _ ≤ ∑ j ∈ s, ‖p.eval (v j)‖ * ‖(b j).eval z‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul_le _ _))
    _ ≤ ∑ j ∈ s, M * ((∑ i ∈ Finset.range (n + 1), ‖(b j).coeff i‖) * (1 + ‖z‖) ^ n) :=
        Finset.sum_le_sum fun j hj => mul_le_mul (h j (Finset.mem_range.1 hj))
          (eval_norm_le _ ((deg j hj).trans (Nat.sub_le n 1)) z) (norm_nonneg _) hM
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

/-! ### The Taylor expansion of the expectation -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The exponential moment of |X|/s for X normal of variance 2 s². -/
lemma exp_abs_moment {X : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hX : HasLaw X (gaussianReal 0 (2 * (s ^ 2).toNNReal)) P) :
    eLpNorm (fun ω => Real.exp (2 * |X ω| / s)) 2 P ≤ ENNReal.ofReal (2 * Real.exp 8) := by
  have m : AEMeasurable X P := hX.aemeasurable
  have mg (c : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P =
      ENNReal.ofReal (Real.exp (s ^ 2 * c ^ 2)) := by
    have i : Integrable (fun ω => Real.exp (c * X ω)) P := by
      have := (integrable_exp_mul_gaussianReal (μ := 0) (v := 2 * (s ^ 2).toNNReal) c)
      rw [← hX.map_eq] at this
      exact this.comp_aemeasurable m
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun ω => (Real.exp_pos _).le)]
    have := mgf_gaussianReal hX c
    rw [mgf] at this
    rw [this]
    congr 2
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  have ms : AEStronglyMeasurable (fun ω => Real.exp (2 * |X ω| / s)) P :=
    (Real.measurable_exp.comp_aemeasurable
      (((continuous_abs.measurable.comp_aemeasurable m).const_mul 2).div_const s)
      ).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ms]
  have b : ∫⁻ ω, ‖Real.exp (2 * |X ω| / s)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P ≤
      ENNReal.ofReal (2 * Real.exp 16) := by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (4 / s * X ω)) +
          ENNReal.ofReal (Real.exp (-(4 / s) * X ω))) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [Real.eNorm_of_nonneg (Real.exp_pos _).le, ENNReal.toReal_ofNat,
            ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
            ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_mul]
          rcases abs_cases (X ω) with ⟨h, -⟩ | ⟨h, -⟩
          · rw [h, show 2 * X ω / s * 2 = 4 / s * X ω by ring]
            linarith [Real.exp_pos (-(4 / s) * X ω)]
          · rw [h, show 2 * -X ω / s * 2 = -(4 / s) * X ω by ring]
            linarith [Real.exp_pos (4 / s * X ω)]
      _ = _ := by
          have m4 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (4 / s * X ω))) P :=
            (Real.measurable_exp.comp_aemeasurable (m.const_mul _)).ennreal_ofReal
          rw [lintegral_add_left' m4, mg, mg, ← ENNReal.ofReal_add (Real.exp_pos _).le
            (Real.exp_pos _).le]
          congr 1
          rw [show s ^ 2 * (4 / s) ^ 2 = 16 by field_simp; norm_num,
            show s ^ 2 * (-(4 / s)) ^ 2 = 16 by field_simp; norm_num]
          ring
  refine (ENNReal.rpow_le_rpow b (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : Real.exp 16 = Real.exp 8 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [this]
  nlinarith [Real.exp_pos 8]

omit [IsProbabilityMeasure P] in
/-- Cauchy-Schwarz with norms. -/
lemma integral_mul_le {f g : Ω → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hf : eLpNorm f 2 P ≤ ENNReal.ofReal A) (hg : eLpNorm g 2 P ≤ ENNReal.ofReal A') :
    Integrable (fun ω => |f ω| * |g ω|) P ∧ ∫ ω, |f ω| * |g ω| ∂P ≤ A * A' := by
  have lf : MemLp f 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hf.trans_lt ENNReal.ofReal_lt_top)
  have lg : MemLp g 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hg.trans_lt ENNReal.ofReal_lt_top)
  have i : Integrable (fun ω => |f ω| * |g ω|) P := lf.norm.integrable_mul lg.norm
  refine ⟨i, ?_⟩
  have h : ∫⁻ ω, ENNReal.ofReal (|f ω| * |g ω|) ∂P ≤ ENNReal.ofReal (A * A') := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      lf.aestronglyMeasurable.eNorm lg.aestronglyMeasurable.eNorm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      lf.aestronglyMeasurable] at hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      lg.aestronglyMeasurable] at hg
    rw [ENNReal.ofReal_mul hA]
    refine le_trans ?_ (this.trans (mul_le_mul' (by simpa using hf) (by simpa using hg)))
    refine lintegral_mono fun ω => ?_
    simp [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun ω => by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

lemma pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ n.factorial * Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx n
  rwa [div_le_iff₀ (by exact_mod_cast n.factorial_pos), mul_comm] at this

omit [IsProbabilityMeasure P] in
/-- The Taylor expansion of E[J exp(wX)] for |w| s ≤ 1. -/
lemma taylor_moment {J Y : Ω → ℝ} {s A : ℝ} (hs : 0 < s) (hA : 0 ≤ A)
    (hY : HasLaw Y (gaussianReal 0 (2 * (s ^ 2).toNNReal)) P)
    (hJ : eLpNorm J 2 P ≤ ENNReal.ofReal A) (n : ℕ) (w : ℂ) (hw : ‖w‖ * s ≤ 1) :
    Integrable (fun ω => (J ω : ℂ) * Complex.exp (w * Y ω)) P ∧
    ‖∫ ω, (J ω : ℂ) * Complex.exp (w * Y ω) ∂P -
      ∑ k ∈ Finset.range n, w ^ k / k.factorial * ∫ ω, (J ω : ℂ) * (Y ω : ℂ) ^ k ∂P‖ ≤
      (n.factorial * (A * (2 * Real.exp 8))) * (‖w‖ * s) ^ n := by
  have mY : AEMeasurable Y P := hY.aemeasurable
  have lJ : MemLp J 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hJ.trans_lt ENNReal.ofReal_lt_top)
  have mJ : AEStronglyMeasurable (fun ω => (J ω : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable lJ.aestronglyMeasurable
  have mYc : AEStronglyMeasurable (fun ω => (Y ω : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable mY.aestronglyMeasurable
  obtain ⟨i0, b0⟩ := integral_mul_le hA (by positivity) hJ (exp_abs_moment hs hY)
  have pos (ω : Ω) : |Real.exp (2 * |Y ω| / s)| = Real.exp (2 * |Y ω| / s) :=
    abs_of_pos (Real.exp_pos _)
  simp only [pos] at i0 b0
  have two (ω : Ω) : Real.exp (2 * |Y ω| / s) = Real.exp (|Y ω| / s) * Real.exp (|Y ω| / s) := by
    rw [← Real.exp_add]; congr 1; ring
  have wY (ω : Ω) : ‖w * (Y ω : ℂ)‖ ≤ |Y ω| / s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ hs]
    nlinarith [abs_nonneg (Y ω)]
  have one (ω : Ω) : 1 ≤ Real.exp (|Y ω| / s) := Real.one_le_exp (by positivity)
  have i1 : Integrable (fun ω => (J ω : ℂ) * Complex.exp (w * Y ω)) P := by
    refine i0.mono' (mJ.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (mYc.const_mul w))) (.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.2 (wY ω)).trans ?_)
    rw [two]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one ω)
  have i2 (k : ℕ) : Integrable (fun ω => (J ω : ℂ) * (Y ω : ℂ) ^ k) P := by
    refine (i0.const_mul (s ^ k * k.factorial)).mono' (mJ.mul (mYc.pow k))
      (.of_forall fun ω => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 := pow_le_exp (div_nonneg (abs_nonneg (Y ω)) hs.le) k
    have h2 : |Y ω| ^ k = s ^ k * (|Y ω| / s) ^ k := by
      rw [← mul_pow, mul_div_cancel₀ _ hs.ne']
    calc |J ω| * |Y ω| ^ k ≤ |J ω| * (s ^ k * (k.factorial * Real.exp (|Y ω| / s))) := by
          rw [h2]; gcongr
      _ ≤ |J ω| * (s ^ k * (k.factorial * Real.exp (2 * |Y ω| / s))) := by
          rw [two]
          gcongr
          exact le_mul_of_one_le_left (Real.exp_pos _).le (one ω)
      _ = _ := by ring
  refine ⟨i1, ?_⟩
  have e : ∫ ω, (J ω : ℂ) * Complex.exp (w * Y ω) ∂P -
      ∑ k ∈ Finset.range n, w ^ k / k.factorial * ∫ ω, (J ω : ℂ) * (Y ω : ℂ) ^ k ∂P =
      ∫ ω, (J ω : ℂ) * (Complex.exp (w * Y ω) -
        ∑ k ∈ Finset.range n, (w * Y ω) ^ k / k.factorial) ∂P := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (i2 k).const_mul _,
      ← integral_sub i1 (integrable_finsetSum _ fun k _ => (i2 k).const_mul _)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  rw [e]
  have i3 := i0.const_mul (n.factorial * (‖w‖ * s) ^ n : ℝ)
  refine (norm_integral_le_of_norm_le i3 (.of_forall fun ω => ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 := Complex.norm_exp_sub_sum_le_norm_mul_exp (w * Y ω) n
    have h1 := pow_le_exp (div_nonneg (abs_nonneg (Y ω)) hs.le) n
    have h2 : ‖w * (Y ω : ℂ)‖ ^ n = (‖w‖ * s) ^ n * (|Y ω| / s) ^ n := by
      rw [← mul_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      congr 1
      field_simp
    calc _ ≤ |J ω| * (‖w * (Y ω : ℂ)‖ ^ n * Real.exp ‖w * (Y ω : ℂ)‖) := by gcongr
      _ ≤ |J ω| * (((‖w‖ * s) ^ n * (n.factorial * Real.exp (|Y ω| / s))) *
          Real.exp (|Y ω| / s)) := by
          rw [h2]
          gcongr
          exact wY ω
      _ = _ := by rw [two]; ring
  · rw [integral_const_mul]
    calc _ ≤ n.factorial * (‖w‖ * s) ^ n * (A * (2 * Real.exp 8)) := by gcongr
      _ = _ := by ring

/-- The Taylor polynomial of h w² exp(v w²). -/
def meanPoly (h v : ℝ) (m : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range m, C ((h * v ^ k / k.factorial : ℝ) : ℂ) * X ^ (2 * k + 2)

lemma meanPoly_near {h s : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (hs : 0 ≤ s) (m : ℕ) (w : ℂ)
    (hw : ‖w‖ * s ≤ 1) :
    ‖(h : ℂ) * w ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * w ^ 2) - (meanPoly h (s ^ 2) m).eval w‖ ≤
      3 * ‖w‖ ^ 2 * (‖w‖ * s) ^ (2 * m) := by
  have e : (meanPoly h (s ^ 2) m).eval w = (h : ℂ) * w ^ 2 *
      ∑ k ∈ Finset.range m, (((s ^ 2 : ℝ) : ℂ) * w ^ 2) ^ k / k.factorial := by
    rw [meanPoly, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    ring
  have b := Complex.norm_exp_sub_sum_le_norm_mul_exp (((s ^ 2 : ℝ) : ℂ) * w ^ 2) m
  have n1 : ‖((s ^ 2 : ℝ) : ℂ) * w ^ 2‖ = (‖w‖ * s) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
    ring
  have n2 : (‖w‖ * s) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hw
  rw [e, ← mul_sub, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh]
  rw [n1] at b
  have e3 : Real.exp ((‖w‖ * s) ^ 2) ≤ 3 :=
    (Real.exp_le_exp.2 n2).trans (by linarith [Real.exp_one_lt_d9])
  calc _ ≤ 1 * ‖w‖ ^ 2 * (((‖w‖ * s) ^ 2) ^ m * 3) := by gcongr; exact b.trans (by gcongr)
    _ = _ := by rw [← pow_mul]; ring

lemma meanPoly_degree (h v : ℝ) (m : ℕ) : (meanPoly h v m).natDegree < 2 * m + 1 := by
  refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := Finset.mem_range.1 hk
  omega

/-- **The mean at an imaginary argument.** -/
theorem extrapolate (m : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (J Y : Ω → ℝ)
      (s h ε A p : ℝ), 0 < s → s ≤ 1 → 0 ≤ h → h ≤ 1 → 0 ≤ A → 0 ≤ ε →
      HasLaw Y (gaussianReal 0 (2 * (s ^ 2).toNNReal)) P →
      eLpNorm J 2 P ≤ ENNReal.ofReal A →
      (∀ w : ℝ, |w| ≤ 1 / 2 →
        |∫ ω, J ω * Real.exp (w * Y ω - s ^ 2 * w ^ 2) ∂P - h * w ^ 2| ≤ ε) →
      |p| * s ≤ 1 →
      ‖∫ ω, (J ω : ℂ) * Complex.exp (Complex.I * p * Y ω + s ^ 2 * p ^ 2) ∂P + h * p ^ 2‖ ≤
        C₀ * (A + 1) * ((1 + |p|) ^ (2 * m + 1) * (s ^ (2 * m) + ε) +
          (1 + |p| ^ 2) * (|p| * s) ^ (2 * m)) := by
  obtain ⟨Λ, hΛ, inter⟩ := interpolation (2 * m + 1)
  set f : ℝ := (2 * m + 1).factorial * (2 * Real.exp 8) + 6 with hf
  have f0 : 0 ≤ f := by positivity
  refine ⟨3 * (3 * f * (Λ + 1)), by positivity, ?_⟩
  intro Ω _ P _ J Y s h ε A p hs hs1 hh hh1 hA hε hY hJ real hp
  set n := 2 * m + 1 with hn
  -- the polynomial of the Taylor expansion, and its difference with that of the mean
  let T : ℂ[X] := ∑ k ∈ Finset.range n,
    C ((∫ ω, (J ω : ℂ) * (Y ω : ℂ) ^ k ∂P) / k.factorial) * X ^ k
  have Te (w : ℂ) : T.eval w =
      ∑ k ∈ Finset.range n, w ^ k / k.factorial * ∫ ω, (J ω : ℂ) * (Y ω : ℂ) ^ k ∂P := by
    simp only [T, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun k _ => by ring
  have Td : T.natDegree < n := by
    refine Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
      (Nat.sub_lt (by omega) one_pos : n - 1 < n)
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hk
    omega
  let q := meanPoly h (s ^ 2) m
  let G : ℂ → ℂ := fun w => ∫ ω, (J ω : ℂ) * Complex.exp (w * Y ω) ∂P
  have near (w : ℂ) (hw : ‖w‖ * s ≤ 1) :
      ‖(T - q).eval w - (G w - h * w ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * w ^ 2))‖ ≤
        f * (A + 1) * ((1 + ‖w‖ ^ 2) * (‖w‖ * s) ^ (2 * m)) := by
    have t1 := (taylor_moment hs hA hY hJ n w hw).2
    have t2 := meanPoly_near hh hh1 hs.le m w hw
    rw [← Te] at t1
    have x0 : 0 ≤ ‖w‖ * s := by positivity
    have t3 : (‖w‖ * s) ^ n ≤ (‖w‖ * s) ^ (2 * m) := pow_le_pow_of_le_one x0 hw (by omega)
    have x1 : 0 ≤ (‖w‖ * s) ^ (2 * m) := by positivity
    have t4 : ‖(T - q).eval w - (G w - h * w ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * w ^ 2))‖ ≤
        ‖G w - T.eval w‖ +
          ‖(h : ℂ) * w ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * w ^ 2) - q.eval w‖ := by
      rw [← norm_neg (G w - _)]
      refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le _ _)
      rw [eval_sub]
      ring
    refine t4.trans ((add_le_add t1 t2).trans ?_)
    have g0 : (0 : ℝ) ≤ n.factorial * (2 * Real.exp 8) := by positivity
    calc _ ≤ (n.factorial * (2 * Real.exp 8)) * A * (‖w‖ * s) ^ (2 * m) +
          3 * ‖w‖ ^ 2 * (‖w‖ * s) ^ (2 * m) := by
          have := mul_le_mul_of_nonneg_left t3 (mul_nonneg g0 hA)
          linarith
      _ ≤ _ := by
          rw [hf]
          have w0 : 0 ≤ ‖w‖ ^ 2 := by positivity
          have : (n.factorial * (2 * Real.exp 8)) * A + 3 * ‖w‖ ^ 2 ≤
              (n.factorial * (2 * Real.exp 8) + 6) * (A + 1) * (1 + ‖w‖ ^ 2) := by
            nlinarith [mul_nonneg g0 hA, mul_nonneg (mul_nonneg g0 hA) w0, mul_nonneg g0 w0,
              mul_nonneg hA w0]
          have := mul_le_mul_of_nonneg_right this x1
          linarith
  -- small at the nodes
  have atNode (j : ℕ) : ‖(T - q).eval (node j : ℂ)‖ ≤ 3 * f * (A + 1) * (s ^ (2 * m) + ε) := by
    have w0 := node_pos j
    have w1 := node_le j
    have nw : ‖(node j : ℂ)‖ = node j := by
      rw [Complex.norm_real, Real.norm_of_nonneg w0.le]
    have a := near (node j) (by rw [nw]; nlinarith)
    have b := real (node j) (by rw [abs_of_pos w0]; exact w1)
    set w := node j
    have c : G w - h * (w : ℂ) ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * (w : ℂ) ^ 2) =
        ((Real.exp (s ^ 2 * w ^ 2) *
          (∫ ω, J ω * Real.exp (w * Y ω - s ^ 2 * w ^ 2) ∂P - h * w ^ 2) : ℝ) : ℂ) := by
      have : G w = ((∫ ω, J ω * Real.exp (w * Y ω) ∂P : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun ω => ?_)
        push_cast
        ring_nf
      have r : ∫ ω, J ω * Real.exp (w * Y ω) ∂P = Real.exp (s ^ 2 * w ^ 2) *
          ∫ ω, J ω * Real.exp (w * Y ω - s ^ 2 * w ^ 2) ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω => ?_)
        change J ω * Real.exp (w * Y ω) =
          Real.exp (s ^ 2 * w ^ 2) * (J ω * Real.exp (w * Y ω - s ^ 2 * w ^ 2))
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      rw [this, r]
      push_cast
      ring
    have e3 : Real.exp (s ^ 2 * w ^ 2) ≤ 3 := by
      refine (Real.exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans (by linarith [Real.exp_one_lt_d9])
      have : (s * w) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
      nlinarith
    have d : ‖G w - h * (w : ℂ) ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * (w : ℂ) ^ 2)‖ ≤ 3 * ε := by
      rw [c, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul e3 b (abs_nonneg _) (by norm_num)
    rw [nw] at a
    have p1 : (w * s) ^ (2 * m) ≤ s ^ (2 * m) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have s0 : 0 ≤ s ^ (2 * m) := by positivity
    have a' : f * (A + 1) * ((1 + w ^ 2) * (w * s) ^ (2 * m)) ≤
        f * (A + 1) * (2 * s ^ (2 * m)) := by
      gcongr
      nlinarith
    have tri := norm_le_norm_sub_add ((T - q).eval (w : ℂ))
      (G w - h * (w : ℂ) ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * (w : ℂ) ^ 2))
    have f6 : 6 ≤ f := le_add_of_nonneg_left (by positivity)
    have f1 : 1 ≤ f * (A + 1) := by nlinarith
    have fs : 0 ≤ f * (A + 1) * s ^ (2 * m) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right f1 hε]
  -- the argument ip
  have small := inter (T - q) _ ((natDegree_sub_le _ _).trans_lt
    (max_lt Td (meanPoly_degree _ _ _))) (by positivity) (fun j _ => atNode j) (Complex.I * p)
  have nz : ‖Complex.I * (p : ℂ)‖ = |p| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have a := near (Complex.I * p) (by rwa [nz])
  rw [nz] at a small
  have sq : (Complex.I * (p : ℂ)) ^ 2 = -(p : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [sq] at a
  have fin : ∫ ω, (J ω : ℂ) * Complex.exp (Complex.I * p * Y ω + s ^ 2 * p ^ 2) ∂P + h * p ^ 2 =
      Complex.exp ((s ^ 2 * p ^ 2 : ℝ) : ℂ) * (G (Complex.I * p) -
        h * -(p : ℂ) ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * -(p : ℂ) ^ 2)) := by
    have r : ∫ ω, (J ω : ℂ) * Complex.exp (Complex.I * p * Y ω + s ^ 2 * p ^ 2) ∂P =
        Complex.exp ((s ^ 2 * p ^ 2 : ℝ) : ℂ) * G (Complex.I * p) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      change (J ω : ℂ) * Complex.exp (Complex.I * p * Y ω + s ^ 2 * p ^ 2) =
        Complex.exp ((s ^ 2 * p ^ 2 : ℝ) : ℂ) * ((J ω : ℂ) * Complex.exp (Complex.I * p * Y ω))
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have c : Complex.exp ((s ^ 2 * p ^ 2 : ℝ) : ℂ) *
        Complex.exp (((s ^ 2 : ℝ) : ℂ) * -(p : ℂ) ^ 2) = 1 := by
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      push_cast
      ring
    rw [r, mul_sub, sub_eq_add_neg]
    congr 1
    linear_combination (-(h : ℂ) * p ^ 2) * c
  have e3 : Real.exp (s ^ 2 * p ^ 2) ≤ 3 := by
    refine (Real.exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans (by linarith [Real.exp_one_lt_d9])
    have : (|p| * s) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hp
    rw [mul_pow, sq_abs] at this
    linarith
  rw [fin, norm_mul, Complex.norm_exp_ofReal]
  set Z := G (Complex.I * p) - h * -(p : ℂ) ^ 2 * Complex.exp (((s ^ 2 : ℝ) : ℂ) * -(p : ℂ) ^ 2)
  have bz : ‖Z‖ ≤ f * (A + 1) * ((1 + |p| ^ 2) * (|p| * s) ^ (2 * m)) +
      Λ * (1 + |p|) ^ n * (3 * f * (A + 1) * (s ^ (2 * m) + ε)) := by
    have := norm_le_norm_sub_add Z ((T - q).eval (Complex.I * p))
    rw [norm_sub_rev Z ((T - q).eval (Complex.I * p))] at this
    exact this.trans (add_le_add a small)
  have u1 : 0 ≤ f * (A + 1) * ((1 + |p| ^ 2) * (|p| * s) ^ (2 * m)) := by positivity
  have u2 : 0 ≤ f * (A + 1) * ((1 + |p|) ^ n * (s ^ (2 * m) + ε)) := by positivity
  calc _ ≤ 3 * (f * (A + 1) * ((1 + |p| ^ 2) * (|p| * s) ^ (2 * m)) +
        Λ * (1 + |p|) ^ n * (3 * f * (A + 1) * (s ^ (2 * m) + ε))) :=
        mul_le_mul e3 bz (norm_nonneg _) (by norm_num)
    _ ≤ 3 * (3 * f * (Λ + 1)) * (A + 1) * ((1 + |p|) ^ n * (s ^ (2 * m) + ε) +
          (1 + |p| ^ 2) * (|p| * s) ^ (2 * m)) := by
        nlinarith [mul_nonneg hΛ u1, mul_nonneg hΛ u2]
    _ = _ := by ring

end TetrominoDeposition.Goe.Jump
