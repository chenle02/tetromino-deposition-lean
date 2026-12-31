/-
Le Chen. L:mix-rate: the rate at the gain one is bounded, uniformly in the
fraction. In one unit of sticky time the launches at one site form a Poisson count of mean 1/α,
and the gain asks for a fixed number of standard deviations above the mean. The chance of that is
bounded below by a change of rate, Chebyshev and Cauchy-Schwarz.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Reduce
public import TetrominoDeposition.Cell.RateChangeRatio
public import TetrominoDeposition.Ring.PoissonMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.FastPathRate

open Graphical Cell
open Cell.Extra (tilt)
open Ages (Diagram)

universe v

/-- The square of the tilted weight. -/
lemma weight_sq (lam r : Time) (c : ℕ) : Extra.weight lam r 1 c ^ 2 =
    Extra.weight (2 * lam + lam ^ 2) r 1 c * ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * r)) := by
  unfold Extra.weight
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : (1 + ((2 * lam + lam ^ 2 : Time) : ℝ)) = (1 + (lam : ℝ)) ^ 2 := by push_cast; ring
  rw [e, mul_assoc, ← Real.exp_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm (1 * c) 2,
    pow_two (Real.exp _), ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- Cauchy-Schwarz for the change of rate. -/
lemma tilt_sq (lam r : Time) (A : Set ℕ) :
    poissonMeasure (r + lam * r) A ^ 2 ≤
      poissonMeasure r A * ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * r)) := by
  have t := tilt lam r 1 (.inl le_rfl) A
  simp only [Nat.cast_one, one_mul] at t
  have u := tilt (2 * lam + lam ^ 2) r 1 (.inl le_rfl) univ
  simp only [indicator_univ, Pi.one_apply, mul_one, measure_univ] at u
  have mw : Measurable fun c => Extra.weight lam r 1 c := measurable_of_countable _
  have mi : Measurable (A.indicator (1 : ℕ → ℝ≥0∞)) := measurable_of_countable _
  have hol := ENNReal.lintegral_mul_le_Lp_mul_Lq (poissonMeasure r) Real.HolderConjugate.two_two
    mi.aemeasurable mw.aemeasurable
  have e1 : ∫⁻ c, A.indicator (1 : ℕ → ℝ≥0∞) c ^ (2 : ℝ) ∂poissonMeasure r =
      poissonMeasure r A := by
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := A))]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ A <;> simp [indicator, hc]
  have e2 : ∫⁻ c, Extra.weight lam r 1 c ^ (2 : ℝ) ∂poissonMeasure r =
      ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * r)) := by
    simp only [ENNReal.rpow_two, weight_sq]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, u, one_mul]
  have e0 : ∫⁻ c, (A.indicator (1 : ℕ → ℝ≥0∞) * fun c => Extra.weight lam r 1 c) c
      ∂poissonMeasure r =
      poissonMeasure (r + lam * r) A := by
    rw [← t]
    exact lintegral_congr fun c => mul_comm _ _
  rw [e0, e1, e2] at hol
  rw [← ENNReal.rpow_two]
  refine (ENNReal.rpow_le_rpow hol (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- A Poisson count exceeds its mean by G standard deviations with a chance bounded below. -/
theorem poisson_high {G : ℝ} (hG : 0 ≤ G) {r : Time} (hr : 1 ≤ (r : ℝ)) :
    Real.exp (-((2 * G + 4) ^ 2)) / 4 ≤
      (poissonMeasure r).real {n : ℕ | (r : ℝ) + G * √(r : ℝ) ≤ n} := by
  let K := 2 * G + 4
  let s := √(r : ℝ)
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hr
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hss : s ^ 2 = r := Real.sq_sqrt hr0.le
  have hK : 0 < K := by positivity
  let lam : Time := (K / s).toNNReal
  have hlam : (lam : ℝ) = K / s := Real.coe_toNNReal _ (by positivity)
  let q : Time := r + lam * r
  have hq : (q : ℝ) = r + K * s := by
    simp only [q, NNReal.coe_add, NNReal.coe_mul, hlam, ← hss]
    field_simp
  let A : Set ℕ := {n : ℕ | (r : ℝ) + G * s ≤ n}
  have law : HasLaw (id : ℕ → ℕ) (poissonMeasure q) (poissonMeasure q) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  -- Chebyshev at the higher rate
  have low : (poissonMeasure q).real Aᶜ ≤ 1 / 2 := by
    have hc : 0 < (K - G) * s := mul_pos (by simp only [K]; linarith) hs0
    have ch := meas_ge_le_variance_div_sq (Ring.poisson_memLp measurable_id law) hc
    rw [Ring.poisson_variance measurable_id law] at ch
    have mean : ∫ n : ℕ, ((id n : ℕ) : ℝ) ∂poissonMeasure q = q :=
      Ring.poisson_mean measurable_id law
    rw [mean] at ch
    have sub : Aᶜ ⊆ {n : ℕ | (K - G) * s ≤ |((id n : ℕ) : ℝ) - q|} := by
      intro n hn
      have hn' : (n : ℝ) < r + G * s := not_le.mp hn
      change (K - G) * s ≤ |(n : ℝ) - q|
      rw [hq]
      refine le_trans ?_ (neg_le_abs _)
      linarith
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans ch)
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity), hq, mul_pow, ← hss]
    have e : K - G = G + 4 := by simp only [K]; ring
    rw [e]
    have h2 : K * s ≤ K * s ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK.le
    have h3 : 1 + K ≤ 1 / 2 * (G + 4) ^ 2 := by simp only [K]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg s)]
  have half : 1 / 2 ≤ (poissonMeasure q).real A := by
    have := probReal_compl_eq_one_sub (μ := poissonMeasure q) (MeasurableSet.of_discrete (s := A))
    linarith
  have cs := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
    (tilt_sq lam r A)
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at cs
  have e : (lam : ℝ) ^ 2 * r = K ^ 2 := by rw [hlam, ← hss]; field_simp
  rw [e] at cs
  change (poissonMeasure q).real A ^ 2 ≤ (poissonMeasure r).real A * Real.exp (K ^ 2) at cs
  change Real.exp (-(K ^ 2)) / 4 ≤ (poissonMeasure r).real A
  have h4 : 1 / 4 ≤ (poissonMeasure r).real A * Real.exp (K ^ 2) := by nlinarith
  rw [Real.exp_neg]
  have hE := Real.exp_pos (K ^ 2)
  calc (Real.exp (K ^ 2))⁻¹ / 4 = 1 / 4 * (Real.exp (K ^ 2))⁻¹ := by ring
    _ ≤ (poissonMeasure r).real A * Real.exp (K ^ 2) * (Real.exp (K ^ 2))⁻¹ :=
      mul_le_mul_of_nonneg_right h4 (inv_pos.mpr hE).le
    _ = _ := mul_inv_cancel_right₀ hE.ne' _

/-- **The rate at the gain one is bounded.** -/
theorem rateOne : RateOne.{v} := by
  obtain ⟨_, _, H⟩ := uniformScore.{v} 0 le_rfl
  let G : ℝ := 2 + 8 * (Real.exp 1 + 1)
  have hG : 0 ≤ G := by positivity
  let p := Real.exp (-((2 * G + 4) ^ 2)) / 4
  have hp : 0 < p := by positivity
  refine ⟨|Real.log p| + 1, by positivity, fun S _ X => ?_⟩
  have ha : (0 : ℝ) < X.α := X.pos
  have hd : 0 < X.d := Ages.SpeedInputProof.d_pos' X
  let T := X.physical ((1 : ℕ) : ℝ)
  have hT : (T : ℝ) = 1 / (X.α : ℝ) := by
    refine (time_eq X 1).trans ?_
    rw [Nat.cast_one]
  have hT1 : 1 ≤ (T : ℝ) := by
    rw [hT, le_div_iff₀ ha, one_mul]
    exact X.α.property.2
  have hsT : √(T : ℝ) = 1 / X.d := by
    rw [hT, ← d_sq X, ← one_div_pow, Real.sqrt_sq (by positivity)]
  have hg : X.speed 0 ≤ 1 + 8 * (Real.exp 1 + 1) := (H S X).2.2.2.2.2
  have h := X.clocks
  have hlaw := h.1.2.2.2.2 0 0 T bot_le
  have chance : p ≤ gainChance X 1 1 := by
    refine (poisson_high hG hT1).trans ?_
    rw [gain_eq]
    have e : (poissonMeasure T).real {n : ℕ | (T : ℝ) + G * √(T : ℝ) ≤ n} =
        X.law.real {ω | (T : ℝ) + G * √(T : ℝ) ≤ ((X.N ω 0 T - X.N ω 0 0 : ℕ) : ℝ)} := by
      have h0 : T - 0 = T := tsub_zero T
      rw [h0] at hlaw
      rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.of_discrete]
      rfl
    rw [e]
    refine real_event_le ?_
    filter_upwards [search_event h.1, h.1.2.1] with ω hω hreg hmem
    have a := anchor_score hω.1 hω.2 (marks (X.B ω)) .output 0 T 0
    have hmem' : (T : ℝ) + G * √(T : ℝ) ≤ ((X.N ω 0 T - X.N ω 0 0 : ℕ) : ℝ) := hmem
    rw [(hreg 0).1, Nat.sub_zero] at hmem'
    refine le_trans ?_ (hmem'.trans a)
    change (flatSpeed X + X.d * 1) * (T : ℝ) ≤ _
    have v : flatSpeed X = X.d * X.speed 0 + (1 - (X.α : ℝ)) := by
      rw [flatSpeed, Diagram.speed, zero_div, Diagram.drift]
      have := d_sq X
      field_simp
      rw [this]
      ring
    have e2 : (flatSpeed X + X.d * 1) * (T : ℝ) = T - 1 + (X.speed 0 + 1) / X.d := by
      rw [v, hT, ← d_sq X]
      field_simp
      ring
    rw [e2, hsT]
    have h3 : (X.speed 0 + 1) / X.d ≤ G * (1 / X.d) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by simp only [G]; linarith) hd.le
    linarith
  refine (rate_le_cost X 1 le_rfl).trans ?_
  have hl := Real.log_le_log hp chance
  rw [gainCost, Nat.cast_one, div_one]
  linarith [neg_le_abs (Real.log p)]

end TetrominoDeposition.Mix.FastPathRate
