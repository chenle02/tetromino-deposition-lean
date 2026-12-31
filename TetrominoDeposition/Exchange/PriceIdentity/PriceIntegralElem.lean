/-
Le Chen. Elementary price integral identity:
for h >= 0, integral over [-h, h] of (d - b)_+ minus h^2/2 and h*d equals
(1/2) * (d^2 - (|d| - h)_+^2).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TetrominoDeposition.Exchange.PriceIdentityTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

lemma intervalIntegrable_linear_sub (c a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => c - x) volume a b :=
  (by fun_prop : Continuous (fun x : ℝ => c - x)).intervalIntegrable a b

lemma intervalIntegral_linear_sub (c a b : ℝ) :
    (∫ x in a..b, (c - x)) = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
    (continuous_const : Continuous (fun _ : ℝ => c)).intervalIntegrable a b
  have hi : IntervalIntegrable (fun x : ℝ => x) volume a b :=
    continuous_id.intervalIntegrable a b
  have hpow1 : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 := by
    convert (integral_pow (a := a) (b := b) (n := (1:ℕ))) using 1 <;> norm_num
  rw [intervalIntegral.integral_sub hc hi, intervalIntegral.integral_const, hpow1]
  simp only [smul_eq_mul]
  ring

lemma price_pos_part_integral (d h : ℝ) (hh : 0 ≤ h) :
    (∫ b in (-h)..h, max (d - b) 0) - h ^ 2 / 2 - h * d =
      (1 / 2 : ℝ) * (d ^ 2 - (max (|d| - h) 0) ^ 2) := by
  have hcont : Continuous (fun b : ℝ => max (d - b) 0) := by fun_prop
  by_cases h1 : d ≤ -h
  · have heq : Set.EqOn (fun b : ℝ => max (d - b) 0) (fun _ => (0:ℝ)) (Set.uIcc (-h) h) := by
      intro b hb
      rw [Set.uIcc_of_le (by linarith)] at hb
      have : d - b ≤ 0 := by linarith [hb.1]
      exact max_eq_right this
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    have hd : |d| = -d := abs_of_nonpos (by linarith)
    rw [hd]
    have hmax : max (-d - h) 0 = -d - h := max_eq_left (by linarith)
    rw [hmax]
    ring
  · by_cases h2 : d ≥ h
    · have heq : Set.EqOn (fun b : ℝ => max (d - b) 0) (fun b => d - b) (Set.uIcc (-h) h) := by
        intro b hb
        rw [Set.uIcc_of_le (by linarith)] at hb
        have : 0 ≤ d - b := by linarith [hb.2]
        exact max_eq_left this
      rw [intervalIntegral.integral_congr heq, intervalIntegral_linear_sub]
      have hd : |d| = d := abs_of_nonneg (by linarith)
      rw [hd]
      have hmax : max (d - h) 0 = d - h := max_eq_left (by linarith)
      rw [hmax]
      ring
    · have hdge : -h < d := lt_of_not_ge h1
      have hdle : d < h := lt_of_not_ge h2
      have habs : |d| < h := abs_lt.mpr ⟨hdge, hdle⟩
      have hleft : (∫ b in (-h)..d, max (d - b) 0) = (∫ b in (-h)..d, (d - b)) := by
        apply intervalIntegral.integral_congr
        intro b hb
        rw [Set.uIcc_of_le (by linarith)] at hb
        exact max_eq_left (by linarith [hb.2])
      have hright : (∫ b in d..h, max (d - b) 0) = 0 := by
        have heq : Set.EqOn (fun b : ℝ => max (d - b) 0) (fun _ => (0:ℝ)) (Set.uIcc d h) := by
          intro b hb
          rw [Set.uIcc_of_le (by linarith)] at hb
          exact max_eq_right (by linarith [hb.1])
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      have i1 : IntervalIntegrable (fun b : ℝ => max (d - b) 0) volume (-h) d := hcont.intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun b : ℝ => max (d - b) 0) volume d h := hcont.intervalIntegrable _ _
      have hsplit : (∫ b in (-h)..h, max (d - b) 0) =
          (∫ b in (-h)..d, max (d - b) 0) + ∫ b in d..h, max (d - b) 0 :=
        (intervalIntegral.integral_add_adjacent_intervals i1 i2).symm
      rw [hsplit, hleft, hright, intervalIntegral_linear_sub]
      have hmax : max (|d| - h) 0 = 0 := max_eq_right (by linarith)
      rw [hmax]
      ring

lemma price_pos_part_Icc (d h : ℝ) (hh : 0 ≤ h) :
    (∫ b in Set.Icc (-h) h, max (d - b) 0) - h ^ 2 / 2 - h * d =
      (1 / 2 : ℝ) * (d ^ 2 - (max (|d| - h) 0) ^ 2) := by
  have hIcc : (∫ b in Set.Icc (-h) h, max (d - b) 0) =
      ∫ b in Set.Ioc (-h) h, max (d - b) 0 :=
    MeasureTheory.integral_Icc_eq_integral_Ioc
  rw [hIcc, ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  exact price_pos_part_integral d h hh

end TetrominoDeposition.Exchange.PriceIdentity
