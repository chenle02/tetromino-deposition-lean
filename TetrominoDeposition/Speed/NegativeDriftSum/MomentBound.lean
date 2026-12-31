/-
Le Chen. NegativeDriftSum: pointwise exponential bound and
one-factor moment generating function estimate for variables with
negative mean and a common exponential moment bound.
-/
module

public import TetrominoDeposition.Speed.NegativeDriftSumTarget
public import Mathlib.Probability.Moments.IntegrableExpMul

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Speed
namespace NegativeDriftSum

/-- For `0 < lam ≤ lam₀ / 2`, the second-order Taylor remainder of `exp (lam * b)`
is controlled by `exp (lam₀ * |b|)`. -/
lemma pointwise_exp_bound {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hlam : 0 < lam)
    (hle : lam ≤ lam₀ / 2) (b : ℝ) :
    Real.exp (lam * b) ≤
      1 + lam * b + (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (lam₀ * |b|) := by
  have hc := Complex.norm_exp_sub_sum_le_norm_mul_exp ((lam * b : ℝ) : ℂ) 2
  have hsum : ∑ m ∈ Finset.range 2, ((lam * b : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
      1 + ((lam * b : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hc
  have hexp : Complex.exp (((lam * b : ℝ)) : ℂ) = ((Real.exp (lam * b) : ℝ) : ℂ) :=
    (Complex.ofReal_exp _).symm
  rw [hexp] at hc
  have hnorm : ‖((Real.exp (lam * b) : ℝ) : ℂ) - (1 + ((lam * b : ℝ) : ℂ))‖ =
      |Real.exp (lam * b) - (1 + lam * b)| := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hc
  have hnormb : ‖((lam * b : ℝ) : ℂ)‖ = |lam * b| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnormb] at hc
  have h1 : Real.exp (lam * b) - (1 + lam * b) ≤ (lam * b) ^ 2 * Real.exp |lam * b| := by
    have h := le_trans (le_abs_self _) hc
    simpa only [sq_abs] using h
  have hlam_abs : |lam * b| ≤ lam₀ * |b| / 2 := by
    rw [abs_mul, abs_of_pos hlam]
    have h := mul_le_mul_of_nonneg_right hle (abs_nonneg b)
    linarith
  set u := lam₀ * |b| / 2 with hu_def
  have hu : 0 ≤ u := by positivity
  have hsum3 := Real.sum_le_exp_of_nonneg hu 3
  have hsum3' : u ^ 2 / 2 ≤ Real.exp u := by
    simp [Finset.sum_range_succ] at hsum3
    nlinarith [sq_nonneg u]
  have hu2 : u ^ 2 = lam₀ ^ 2 * b ^ 2 / 4 := by
    rw [hu_def, div_pow, mul_pow, sq_abs]
    ring
  have hb_sq : b ^ 2 ≤ (8 / lam₀ ^ 2) * Real.exp u := by
    have hlam2 : lam₀ ^ 2 * b ^ 2 ≤ 8 * Real.exp u := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < lam₀ ^ 2)]
    nlinarith
  have hrem : (lam * b) ^ 2 * Real.exp |lam * b| ≤
      (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (lam₀ * |b|) := by
    calc (lam * b) ^ 2 * Real.exp |lam * b|
        ≤ (lam * b) ^ 2 * Real.exp u :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlam_abs) (sq_nonneg _)
      _ = lam ^ 2 * b ^ 2 * Real.exp u := by ring
      _ ≤ lam ^ 2 * ((8 / lam₀ ^ 2) * Real.exp u) * Real.exp u := by
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb_sq (sq_nonneg lam)) (Real.exp_pos u).le
          nlinarith
      _ = (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (u + u) := by
          rw [Real.exp_add]
          ring
      _ = (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (lam₀ * |b|) := by
          congr 2
          rw [hu_def]
          ring
  linarith

/-- Integrability of `exp (t * X)` from integrability of `exp (lam₀ * |X|)` when `|t| ≤ lam₀`. -/
lemma exp_integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {lam₀ t : ℝ}
    (hlam₀ : 0 < lam₀) (ht : |t| ≤ lam₀)
    (hmom : Integrable (fun ω => Real.exp (lam₀ * |X ω|)) P) :
    Integrable (fun ω => Real.exp (t * X ω)) P := by
  have hpos : Integrable (fun ω => Real.exp (lam₀ * X ω)) P := by
    refine hmom.mono' ((hX.const_mul lam₀).exp.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hlam₀.le)
  have hneg : Integrable (fun ω => Real.exp (-lam₀ * X ω)) P := by
    refine hmom.mono' ((hX.const_mul (-lam₀)).exp.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (X ω)) hlam₀.le
    linarith
  exact integrable_exp_mul_of_abs_le hpos hneg (by simpa [abs_of_pos hlam₀] using ht)

/-- Integrability of `X` itself from its exponential absolute moment. -/
lemma integrable_id_of_exp_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hmom : Integrable (fun ω => Real.exp (lam₀ * |X ω|)) P) : Integrable X P := by
  refine (hmom.const_mul lam₀⁻¹).mono' hX.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ hlam₀]
  have h := Real.add_one_le_exp (lam₀ * |X ω|)
  have hmul : lam₀ * |X ω| * lam₀ ≤ lam₀ * Real.exp (lam₀ * |X ω|) := by
    nlinarith [abs_nonneg (X ω)]
  nlinarith [sq_nonneg lam₀]

/-- Chernoff MGF estimate for one factor. -/
lemma mgf_le_exp_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {lam₀ c K lam : ℝ}
    (hlam₀ : 0 < lam₀) (hlam : 0 < lam) (hle : lam ≤ lam₀ / 2)
    (hmom : Integrable (fun ω => Real.exp (lam₀ * |X ω|)) P)
    (hmom_le : ∫ ω, Real.exp (lam₀ * |X ω|) ∂P ≤ K)
    (hmean : ∫ ω, X ω ∂P ≤ -c)
    (hquad : 8 * lam ^ 2 * max K 1 / lam₀ ^ 2 ≤ lam * c / 2) :
    mgf X P lam ≤ Real.exp (-(lam * c / 2)) := by
  have hlam_abs : |lam| ≤ lam₀ := by
    rw [abs_of_pos hlam]
    linarith
  have hf_int : Integrable (fun ω => Real.exp (lam * X ω)) P :=
    exp_integrable_of_abs_le hX hlam₀ hlam_abs hmom
  have hB_int : Integrable X P := integrable_id_of_exp_abs hX hlam₀ hmom
  have hC : 0 ≤ 8 * lam ^ 2 / lam₀ ^ 2 := by positivity
  have hK' : K ≤ max K 1 := le_max_left K 1
  have hRHS_int : Integrable
      (fun ω => 1 + lam * X ω + (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (lam₀ * |X ω|)) P :=
    ((integrable_const (1 : ℝ)).add (hB_int.const_mul lam)).add (hmom.const_mul _)
  have h1 : mgf X P lam ≤ ∫ ω, (1 + lam * X ω +
      (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (lam₀ * |X ω|)) ∂P :=
    integral_mono hf_int hRHS_int (fun ω => pointwise_exp_bound hlam₀ hlam hle (X ω))
  have hA : Integrable (fun ω => (1 : ℝ) + lam * X ω) P :=
    (integrable_const (1 : ℝ)).add (hB_int.const_mul lam)
  have hB2 : Integrable (fun ω => (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (lam₀ * |X ω|)) P :=
    hmom.const_mul _
  have h2 : ∫ ω, (1 + lam * X ω + (8 * lam ^ 2 / lam₀ ^ 2) * Real.exp (lam₀ * |X ω|)) ∂P =
      1 + lam * (∫ ω, X ω ∂P) + (8 * lam ^ 2 / lam₀ ^ 2) * ∫ ω, Real.exp (lam₀ * |X ω|) ∂P := by
    rw [integral_add hA hB2, integral_add (integrable_const (1 : ℝ)) (hB_int.const_mul lam),
      integral_const_mul, integral_const_mul]
    simp
  have h3 : 1 + lam * (∫ ω, X ω ∂P) + (8 * lam ^ 2 / lam₀ ^ 2) * ∫ ω, Real.exp (lam₀ * |X ω|) ∂P ≤
      1 - lam * c + (8 * lam ^ 2 / lam₀ ^ 2) * max K 1 := by
    have hmean' := mul_le_mul_of_nonneg_left hmean hlam.le
    have hmom' := mul_le_mul_of_nonneg_left (le_trans hmom_le hK') hC
    nlinarith
  have h4 : 1 - lam * c + (8 * lam ^ 2 / lam₀ ^ 2) * max K 1 ≤ Real.exp (-(lam * c / 2)) := by
    have h := Real.add_one_le_exp (-(lam * c / 2))
    have heq : (8 * lam ^ 2 / lam₀ ^ 2) * max K 1 = 8 * lam ^ 2 * max K 1 / lam₀ ^ 2 := by ring
    rw [heq]
    linarith
  linarith

end NegativeDriftSum
end TetrominoDeposition.Speed
