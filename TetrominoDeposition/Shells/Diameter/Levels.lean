/-
Le Chen. A variable with an exponential moment from events at the
levels 1, 2, ... with exponential tails.
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Shells.Diameter

variable {X : Type*} [MeasurableSpace X]

/-- Weight exp(s(n+1)) for the event at level n+1. -/
def levelSum (s : ℝ) (A : ℕ → Set X) (x : X) : ℝ≥0∞ :=
  ∑' n, (A n).indicator (fun _ => ENNReal.ofReal (Real.exp (s*(n+1)))) x

def levelVar (s : ℝ) (A : ℕ → Set X) (x : X) : ℝ :=
  1 + Real.log (1 + (levelSum s A x).toReal) / s

lemma levelSum_meas (s : ℝ) {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) :
    Measurable (levelSum s A) :=
  Measurable.tsum fun n => measurable_const.indicator (hA n)

lemma levelVar_meas (s : ℝ) {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) :
    Measurable (levelVar s A) :=
  ((Real.measurable_log.comp
    ((levelSum_meas s hA).ennreal_toReal.const_add 1)).div_const s).const_add 1

omit [MeasurableSpace X] in
lemma levelVar_congr (s : ℝ) {A : ℕ → Set X} {x y : X} (h : ∀ n, x ∈ A n ↔ y ∈ A n) :
    levelVar s A x = levelVar s A y := by
  have e : levelSum s A x = levelSum s A y :=
    tsum_congr fun n => by
      by_cases hx : x ∈ A n
      · rw [indicator_of_mem hx, indicator_of_mem ((h n).mp hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun hy => hx ((h n).mpr hy))]
  rw [levelVar, levelVar, e]

omit [MeasurableSpace X] in
lemma exp_levelVar {s : ℝ} (hs : 0 < s) (A : ℕ → Set X) (x : X) :
    Real.exp (s * levelVar s A x) = Real.exp s * (1 + (levelSum s A x).toReal) := by
  have hp : 0 < 1 + (levelSum s A x).toReal := by positivity
  rw [levelVar, mul_add, mul_one, mul_div_cancel₀ _ hs.ne', Real.exp_add, Real.exp_log hp]

omit [MeasurableSpace X] in
lemma one_le_levelVar {s : ℝ} (hs : 0 < s) (A : ℕ → Set X) (x : X) : 1 ≤ levelVar s A x := by
  have h : 0 ≤ Real.log (1 + (levelSum s A x).toReal) :=
    Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := levelSum s A x)])
  have := div_nonneg h hs.le
  rw [levelVar]; linarith

omit [MeasurableSpace X] in
/-- A value whose lower levels all occur is at most the variable. -/
lemma le_levelVar {s : ℝ} (hs : 0 < s) {A : ℕ → Set X} {x : X} (hx : levelSum s A x ≠ ∞)
    {r : ℝ} (h : ∀ n : ℕ, (n:ℝ) + 1 < r → x ∈ A n) : r ≤ levelVar s A x := by
  rcases le_or_gt r 1 with h1 | h1
  · exact h1.trans (one_le_levelVar hs A x)
  obtain ⟨n, hn, hr⟩ : ∃ n : ℕ, (n:ℝ) + 1 < r ∧ r ≤ n + 2 := by
    have h0 : 0 < ⌈r - 1⌉₊ := Nat.ceil_pos.mpr (by linarith)
    refine ⟨⌈r-1⌉₊ - 1, ?_, ?_⟩
    · have := Nat.ceil_lt_add_one (a := r - 1) (by linarith)
      rw [Nat.cast_sub h0, Nat.cast_one]; linarith
    · have := Nat.le_ceil (r - 1)
      rw [Nat.cast_sub h0, Nat.cast_one]; linarith
  have hle : Real.exp (s*(n+1)) ≤ (levelSum s A x).toReal := by
    have h2 : ENNReal.ofReal (Real.exp (s*(n+1))) ≤ levelSum s A x := by
      have := le_tsum (fun n : ℕ =>
        (A n).indicator (fun _ => ENNReal.ofReal (Real.exp (s*(n+1)))) x) n
      rw [indicator_of_mem (h n hn)] at this
      exact this
    have := ENNReal.toReal_mono hx h2
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hlog : s*(n+1) ≤ Real.log (1 + (levelSum s A x).toReal) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have : (n:ℝ)+1 ≤ Real.log (1 + (levelSum s A x).toReal) / s := by
    rw [le_div_iff₀ hs]; linarith
  rw [levelVar]; linarith

/-- The constant of the exponential moment depends on C and s only. -/
def levelBound (C s : ℝ) : ℝ := Real.exp s * (1 + C * (1 - Real.exp (-s))⁻¹)

lemma levelSum_lintegral {μ : Measure X} [IsProbabilityMeasure μ] {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) {C s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (ht : ∀ n : ℕ, μ.real (A n) ≤ C * Real.exp (-(2*s*(n+1)))) :
    ∫⁻ x, levelSum s A x ∂μ ≤ ENNReal.ofReal (C * (1 - Real.exp (-s))⁻¹) := by
  have hq0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hq1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := (hasSum_geometric_of_lt_one hq0 hq1).mul_left C
  unfold levelSum
  rw [lintegral_tsum fun n => (measurable_const.indicator (hA n)).aemeasurable, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable]
  refine tsum_le_tsum fun n => ?_
  rw [lintegral_indicator_const (hA n), ← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (s*(n+1)) * μ.real (A n)
      ≤ Real.exp (s*(n+1)) * (C * Real.exp (-(2*s*(n+1)))) :=
        mul_le_mul_of_nonneg_left (ht n) (Real.exp_pos _).le
    _ = C * Real.exp (-s*(n+1)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ C * Real.exp (-s)^n := by
        rw [← Real.exp_natCast_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le

theorem levels {μ : Measure X} [IsProbabilityMeasure μ] {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) {C s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (ht : ∀ n : ℕ, μ.real (A n) ≤ C * Real.exp (-(2*s*(n+1)))) :
    Integrable (fun x => Real.exp (s * levelVar s A x)) μ ∧
    (∫ x, Real.exp (s * levelVar s A x) ∂μ) ≤ levelBound C s ∧
    ∀ᵐ x ∂μ, ∀ r : ℝ, (∀ n : ℕ, (n:ℝ) + 1 < r → x ∈ A n) → r ≤ levelVar s A x := by
  have hm := levelSum_meas s hA
  have hb := levelSum_lintegral hA hC hs ht
  have hf : ∫⁻ x, levelSum s A x ∂μ ≠ ∞ := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hi : Integrable (fun x => (levelSum s A x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  have hae : ∀ᵐ x ∂μ, levelSum s A x < ∞ := ae_lt_top hm hf
  have h0 : 0 ≤ C * (1 - Real.exp (-s))⁻¹ := by
    have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have : 0 < 1 - Real.exp (-s) := by linarith
    positivity
  simp only [exp_levelVar hs]
  refine ⟨((integrable_const 1).add hi).const_mul _, ?_,
    hae.mono fun x hx r h => le_levelVar hs hx.ne h⟩
  rw [integral_const_mul, integral_add (integrable_const 1) hi, integral_toReal hm.aemeasurable hae]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (by linarith [ENNReal.toReal_le_of_le_ofReal h0 hb])
    (Real.exp_pos _).le

end TetrominoDeposition.Shells.Diameter
