/-
Le Chen. The second moment of the density of added launches is exp(lam² |A|), and
Cauchy–Schwarz: an event of the field with added launches has probability at most the square
root of its old probability times that second moment. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RateChangeClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {N' : Ω' → Counts} {B' : Ω' → Bits}

/-- The square of the density is the density at the rate 2 lam + lam², times
exp(lam² |A|). -/
lemma density_sq (α : unitInterval) (lam : Time) (O : Finset Observation) (x : ClockField) :
    density α lam O x ^ 2 = density α (2 * lam + lam ^ 2) O x *
      ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * size α O)) := by
  unfold density
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have e : (1 + ((2 * lam + lam ^ 2 : Time) : ℝ)) = (1 + (lam : ℝ)) ^ 2 := by
    push_cast
    ring
  have e2 : ((1 + (lam : ℝ)) ^ count O x * Real.exp (-((lam : ℝ) * size α O))) ^ 2 =
      (1 + ((2 * lam + lam ^ 2 : Time) : ℝ)) ^ count O x *
        Real.exp (-(((2 * lam + lam ^ 2 : Time) : ℝ) * size α O)) *
        Real.exp ((lam : ℝ) ^ 2 * size α O) := by
    rw [e, mul_assoc, ← Real.exp_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2,
      pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [e2]

/-- The second moment of the density. -/
lemma density_moment (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    {O : Finset Observation} (hO : Proper O) :
    ∫⁻ ω, density α lam O (fieldOf (N ω) (B ω)) ^ 2 ∂P =
      ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * size α O)) := by
  simp only [density_sq]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have one := rateChange.{u, v} α Ω P N B h Ω' P' N' B' h' (2 * lam + lam ^ 2) O hO
    (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at one
  rw [← one, one_mul]

/-- Cauchy–Schwarz for an event of the field with added launches. -/
lemma added_event (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    {O : Finset Observation} (hO : Proper O) {T : Set ClockField} (hT : MeasurableSet T) :
    (P.prod P') {z | fieldOf (N z.1) (B z.1) + added lam O (fieldOf (N' z.2) (B' z.2)) ∈ T} ^ 2 ≤
      P {ω | fieldOf (N ω) (B ω) ∈ T} *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * size α O)) := by
  have mX : Measurable (clocksOf N B) := clocks_meas h
  have mi : Measurable (T.indicator (1 : ClockField → ℝ≥0∞)) := measurable_one.indicator hT
  have rc := rateChange.{u, v} α Ω P N B h Ω' P' N' B' h' lam O hO _ mi
  have mZ : Measurable (fun z : Ω × Ω' =>
      clocksOf N B z.1 + added lam O (clocksOf N' B' z.2)) :=
    (mX.comp measurable_fst).add ((added_meas lam O).comp ((clocks_meas h').comp measurable_snd))
  have md : Measurable (fun ω => density α lam O (clocksOf N B ω)) :=
    (density_meas α lam O).comp mX
  have e0 : (P.prod P') {z | fieldOf (N z.1) (B z.1) +
      added lam O (fieldOf (N' z.2) (B' z.2)) ∈ T} =
      ∫⁻ ω, T.indicator (1 : ClockField → ℝ≥0∞) (clocksOf N B ω) *
        density α lam O (clocksOf N B ω) ∂P := by
    refine Eq.trans ?_ rc
    exact (lintegral_indicator_one (mZ hT)).symm
  have e1 : ∫⁻ ω, T.indicator (1 : ClockField → ℝ≥0∞) (clocksOf N B ω) ^ (2 : ℝ) ∂P =
      P {ω | fieldOf (N ω) (B ω) ∈ T} := by
    refine Eq.trans ?_ (lintegral_indicator_one (mX hT))
    refine lintegral_congr fun ω => ?_
    have hc : clocksOf N B ω = fieldOf (N ω) (B ω) := rfl
    by_cases hω : fieldOf (N ω) (B ω) ∈ T
    · simp [Set.indicator, hc, hω]
    · simp [Set.indicator, hc, hω]
  have e2 : ∫⁻ ω, density α lam O (clocksOf N B ω) ^ (2 : ℝ) ∂P =
      ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * size α O)) := by
    simp only [ENNReal.rpow_two]
    exact density_moment h h' lam hO
  have hol := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (mi.comp mX).aemeasurable md.aemeasurable
  simp only [Pi.mul_apply, Function.comp_apply] at hol
  rw [e1, e2] at hol
  rw [e0, ← ENNReal.rpow_two]
  refine (ENNReal.rpow_le_rpow hol (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- An event that is null for the field is null for the field with added
launches. -/
lemma added_null (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    {O : Finset Observation} (hO : Proper O) {T : Set ClockField} (hT : MeasurableSet T)
    (h0 : P {ω | fieldOf (N ω) (B ω) ∈ T} = 0) :
    (P.prod P') {z | fieldOf (N z.1) (B z.1) + added lam O (fieldOf (N' z.2) (B' z.2)) ∈ T} = 0 := by
  have e := added_event h h' lam hO hT
  rw [h0, zero_mul] at e
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm e zero_le)

end TetrominoDeposition.Cell.Extra
