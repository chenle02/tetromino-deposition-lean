/-
Le Chen. Exponential and square moments of ring and stream counts from RateOne.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.LineScoreSq
public import TetrominoDeposition.Cell.Colour
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma poisson_exp_integrable (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => Real.exp (t * (n : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have hs := (Real.summable_pow_div_factorial (Real.exp t * (r : ℝ))).mul_left (Real.exp (-(r : ℝ)))
  apply hs.congr
  intro n
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hpow : (Real.exp t * (r : ℝ)) ^ n = Real.exp (t * (n : ℝ)) * (r : ℝ) ^ n := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    ring
  rw [hpow]
  field_simp

lemma poisson_nat_sq_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => ((n : ℝ)) ^ 2) (poissonMeasure r) := by
  have hex := poisson_exp_integrable r 2
  apply hex.mono' (by fun_prop)
  filter_upwards with n
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_exp_two_mul (Nat.cast_nonneg n)

lemma poisson_nat_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  have hex : Integrable (fun n : ℕ => Real.exp ((n : ℝ))) (poissonMeasure r) := by
    simpa using poisson_exp_integrable r 1
  apply hex.mono' (by fun_prop)
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have h1 := Real.add_one_le_exp (n : ℝ)
  linarith

lemma rateOne_count_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Graphical.Counts} (hR : RateOne P N) (a : ℤ) (T : Time) :
    HasLaw (fun ω => N ω a T) (poissonMeasure T) P := by
  obtain ⟨hmeas, hreg, -, -, hpois⟩ := hR
  have hl := hpois a 0 T bot_le
  rw [tsub_zero] at hl
  apply hl.congr
  filter_upwards [hreg] with ω hω
  rw [(hω a).1]
  simp

lemma rateOne_count_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} (hR : RateOne P N) (a : ℤ) (T : Time) :
    Integrable (fun ω => ((N ω a T : ℕ) : ℝ) ^ 2) P :=
  (rateOne_count_hasLaw hR a T).integrable_comp (poisson_nat_sq_integrable T)

lemma rateOne_count_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} (hR : RateOne P N) (a : ℤ) (T : Time) :
    Integrable (fun ω => (N ω a T : ℝ)) P :=
  (rateOne_count_hasLaw hR a T).integrable_comp (poisson_nat_integrable T)

lemma stream_count_le {n : Graphical.Counts} (hn : regular n) (b : Bits)
    (m : Bool) (a : ℤ) (t : Time) : stream m n b a t ≤ n a t := by
  have hsum := (decomposition n hn b).1 a t
  cases m with
  | true => omega
  | false => omega

lemma stream_meas_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (a : ℤ) (m : Bool) (T : Time) :
    Measurable (fun ω => stream m (N ω) (B ω) a T) :=
  ((stream_measurable m).comp (hMC.1.1.prodMk hMC.2.1)).eval.eval

lemma stream_count_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (a : ℤ) (m : Bool) (T : Time) :
    Integrable (fun ω => ((stream m (N ω) (B ω) a T : ℕ) : ℝ) ^ 2) P := by
  have hNs := rateOne_count_sq_integrable hMC.1 a T
  have hm : Measurable (fun ω => ((stream m (N ω) (B ω) a T : ℕ) : ℝ)) :=
    (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp (stream_meas_at hMC a m T)
  apply hNs.mono' (by fun_prop : Measurable (fun ω => ((stream m (N ω) (B ω) a T : ℕ) : ℝ) ^ 2)).aestronglyMeasurable
  filter_upwards [hg] with ω hω
  have hle : ((stream m (N ω) (B ω) a T : ℕ) : ℝ) ≤ ((N ω a T : ℕ) : ℝ) := by
    exact_mod_cast stream_count_le hω.1 (B ω) m a T
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (stream m (N ω) (B ω) a T)]

lemma stream_count_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω)) (a : ℤ) (m : Bool) (T : Time) :
    Integrable (fun ω => ((stream m (N ω) (B ω) a T : ℕ) : ℝ)) P := by
  have hNs := rateOne_count_integrable hMC.1 a T
  have hm : Measurable (fun ω => ((stream m (N ω) (B ω) a T : ℕ) : ℝ)) :=
    (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp (stream_meas_at hMC a m T)
  apply hNs.mono' hm.aestronglyMeasurable
  filter_upwards [hg] with ω hω
  have hle : ((stream m (N ω) (B ω) a T : ℕ) : ℝ) ≤ ((N ω a T : ℕ) : ℝ) := by
    exact_mod_cast stream_count_le hω.1 (B ω) m a T
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

end TetrominoDeposition.Exchange.PriceIdentity
