/-
Le Chen. The exponential rate of the flat score and its mean,
with the fraction kept in sight. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Cell.CentreDuration
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {t θ : ℝ}

/-- A right derivative at most c f keeps f below f(0) exp(ct). -/
lemma growth_le {f f' : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici x) x)
    (hb : ∀ x, 0 ≤ x → f' x ≤ c * f x) (ht : 0 ≤ t) : f t ≤ f 0 * Real.exp (c * t) := by
  have he (x : ℝ) : HasDerivAt (fun y => Real.exp (-(c * y))) (Real.exp (-(c * x)) * -c) x := by
    simpa using (((hasDerivAt_id' x).const_mul c).neg).exp
  have h := slope_duration (f := fun x => Real.exp (-(c * x)) * f x) (D := 0)
    (f' := fun x => Real.exp (-(c * x)) * -c * f x + Real.exp (-(c * x)) * f' x)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(c * x))).continuousOn.mul hc)
    (fun x hx => (he x).hasDerivWithinAt.mul (hd x hx))
    (fun x hx => by nlinarith [mul_le_mul_of_nonneg_left (hb x hx) (Real.exp_pos (-(c * x))).le])
    le_rfl ht
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, zero_mul] at h
  have hp := mul_le_mul_of_nonneg_right (sub_nonpos.mp h) (Real.exp_pos (c * t)).le
  have e : Real.exp (-(c * t)) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
  calc f t = Real.exp (-(c * t)) * f t * Real.exp (c * t) := by
        rw [mul_right_comm, e, one_mul]
    _ ≤ _ := hp

/-- The mean of a function of one coordinate does not depend on the site. -/
lemma site_mean (h : MarkedClocks α P N B) (u : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (z : ℤ) (t : ℝ) :
    readMean P N B u (fun f => φ (f z)) t = readMean P N B u (fun f => φ (f 0)) t :=
  ((same_score (cell_inputs h) .output u t.toNNReal z).comp hφ).integral_eq

/-- Rate of the exponential moment of the flat score at tilt θ. -/
def flatRate (α : unitInterval) (θ : ℝ) : ℝ :=
  (1 - (α : ℝ)) * (Real.exp θ - 1) + α * (Real.exp θ + 1)

lemma intensity_values (α : unitInterval) :
    (intensity α true : ℝ) = α ∧ (intensity α false : ℝ) = 1 - α := by
  have h := intensity_sum α
  constructor
  · rfl
  · have : (intensity α true : ℝ) = α := rfl
    simp only [Fintype.sum_bool] at h
    linarith

lemma site_generator (u : ℝ) (E : (Profile ℝ → ℝ) → ℝ) (G : Profile ℝ → ℝ) :
    localGenerator α u {0} E G =
      α * (E (G ∘ siteLaunch u (0, true)) - E G) +
        (1 - α) * (E (G ∘ siteLaunch u (0, false)) - E G) := by
  rw [localGenerator, Finset.sum_product, Finset.sum_singleton, Fintype.sum_bool,
    (intensity_values α).1, (intensity_values α).2]

lemma sticky_site (u : ℝ) (f : Profile ℝ) :
    siteLaunch u (0, true) f 0 = max (f 0 + 1) (max (f 1 + u) (f (-1) - u)) := by
  have := at_site u (0, true) f
  simpa only [ite_true, zero_add, zero_sub] using this

lemma vertical_site (u : ℝ) (f : Profile ℝ) : siteLaunch u (0, false) f 0 = f 0 + 1 := by
  have := at_site u (0, false) f
  simpa only [Bool.false_eq_true, ite_false] using this

lemma exp_growth (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (ht : 0 ≤ t) :
    readMean P N B 0 (expRead θ fun f => f 0) t ≤ Real.exp (flatRate α θ * t) := by
  let E := readMean P N B 0
  let G := expRead θ fun f : Profile ℝ => f 0
  obtain ⟨-, he, -⟩ := scoreGenerator α hα Ω P N B h 0 {0} _ (site_readout 0)
  have hi (z : ℤ) (x : ℝ) : Integrable (fun ω => Real.exp (θ * scoreProfile N B 0 x ω z)) P :=
    score_exp_int (cell_inputs h) .output 0 z x.toNNReal θ
  have hs (z : ℤ) (x : ℝ) : (∫ ω, Real.exp (θ * scoreProfile N B 0 x ω z) ∂P) = E G x :=
    site_mean h 0 (φ := fun y => Real.exp (θ * y)) (by fun_prop) z x
  have hG := growth_le (f := E G) (c := flatRate α θ) (he θ).1 (fun x hx => ((he θ).2 x hx).2)
    (fun x hx => ?_) ht
  · refine hG.trans_eq ?_
    change readMean P N B 0 G 0 * _ = _
    rw [read_initial h]
    simp [G, expRead]
  · change localGenerator α 0 {0} (fun K => E K x) G ≤ _
    rw [site_generator]
    have h₁ : E (G ∘ siteLaunch 0 (0, false)) x = Real.exp θ * E G x := by
      change (∫ ω, _ ∂P) = _ * ∫ ω, _ ∂P
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [G, expRead, comp_apply, vertical_site]
      rw [mul_add, mul_one, Real.exp_add, mul_comm]
    have hc := (hi 0 x).const_mul (Real.exp θ)
    have ha : Integrable (fun ω => Real.exp θ * Real.exp (θ * scoreProfile N B 0 x ω 0) +
        Real.exp (θ * scoreProfile N B 0 x ω 1)) P := hc.add (hi 1 x)
    have h₂ : E (G ∘ siteLaunch 0 (0, true)) x ≤ (Real.exp θ + 2) * E G x := by
      have hb : E (G ∘ siteLaunch 0 (0, true)) x ≤
          ∫ ω, (Real.exp θ * Real.exp (θ * scoreProfile N B 0 x ω 0) +
            Real.exp (θ * scoreProfile N B 0 x ω 1)) +
              Real.exp (θ * scoreProfile N B 0 x ω (-1)) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
          (ha.add (hi (-1) x)) (.of_forall fun ω => ?_)
        simp only [G, expRead, comp_apply, sticky_site, add_zero, sub_zero]
        have p₀ := Real.exp_pos (θ * scoreProfile N B 0 x ω 0)
        have p₁ := Real.exp_pos (θ * scoreProfile N B 0 x ω 1)
        have p₂ := Real.exp_pos (θ * scoreProfile N B 0 x ω (-1))
        have p := mul_pos (Real.exp_pos θ) p₀
        rcases max_choice (scoreProfile N B 0 x ω 0 + 1)
          (max (scoreProfile N B 0 x ω 1) (scoreProfile N B 0 x ω (-1))) with q | q
        · rw [q, mul_add, mul_one, Real.exp_add, mul_comm (Real.exp _) (Real.exp θ)]
          linarith
        · rw [q]
          rcases max_choice (scoreProfile N B 0 x ω 1) (scoreProfile N B 0 x ω (-1)) with q | q <;>
            rw [q] <;> linarith
      rw [integral_add ha (hi (-1) x), integral_add hc (hi 1 x),
        integral_const_mul, hs, hs, hs] at hb
      linarith
    rw [h₁, flatRate]
    have := mul_le_mul_of_nonneg_left h₂ hα.le
    linarith

/-- The second-order bound with equality at zero and one. -/
lemma exp_quadratic (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Real.exp θ ≤ 1 + θ + (Real.exp 1 - 2) * θ ^ 2 := by
  have hs (x : ℝ) : HasSum (fun n : ℕ => x ^ (n + 2) / (n + 2).factorial)
      (Real.exp x - (1 + x)) := by
    rw [Real.exp_eq_exp_ℝ]
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => x ^ n / n.factorial) 2).mpr
      (NormedSpace.expSeries_div_hasSum_exp x)
    simpa [Finset.sum_range_succ] using this
  have := hasSum_le (fun n : ℕ => ?_) (hs θ) ((hs 1).mul_left (θ ^ 2))
  · linarith
  · rw [one_pow, mul_one_div, pow_add, mul_comm]
    gcongr
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)

lemma flatRate_le (α : unitInterval) :
    flatRate α √(α : ℝ) ≤ √(α : ℝ) * (1 - α) + (Real.exp 1 + 1) * α := by
  have hs := Real.sq_sqrt α.2.1
  have h0 := Real.sqrt_nonneg (α : ℝ)
  have h1 : √(α : ℝ) ≤ 1 := Real.sqrt_le_one.mpr α.2.2
  have hq := exp_quadratic h0 h1
  unfold flatRate
  generalize √(α : ℝ) = x at *
  rw [← hs]
  linarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

/-- The flat mean exceeds the mean number of S launches by at most (e+1)√α t. -/
lemma flat_mean (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (ht : 0 ≤ t) :
    readMean P N B 0 (fun f => f 0) t ≤ (1 - α) * t + (Real.exp 1 + 1) * √(α : ℝ) * t := by
  have hd := Real.sqrt_pos.mpr hα
  have hs := Real.sq_sqrt hα.le
  have hi := (site_readout 0).test.integrable h 0 t
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) (hi.const_mul √(α : ℝ))
    (score_exp_int (cell_inputs h) .output 0 0 t.toNNReal √(α : ℝ))
  rw [integral_const_mul] at hj
  have hb := Real.exp_le_exp.mp (hj.trans (exp_growth h hα ht))
  have := hb.trans (mul_le_mul_of_nonneg_right (flatRate_le α) ht)
  refine le_of_mul_le_mul_left (this.trans_eq ?_) hd
  linear_combination (-(Real.exp 1 + 1) * t) * hs

end TetrominoDeposition.Mix
