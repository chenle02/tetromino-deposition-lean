/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Shells.Diameter.PowerRatios

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {T D u h : ℝ}

/-- The logarithm from any duration is charged at the scale. -/
lemma exit_log (h₀ : 1 ≤ S.t₀) (hT : S.t₀ ≤ T) (hh : h ≤ T) :
    Real.log (2+T/max 1 h) ≤
      Real.log (2+S.t₀) + Real.log (T/max S.t₀ h) := by
  have ha := zero_lt_one.trans_le h₀
  have ht := ha.trans_le hT
  have hp : 0 < max S.t₀ h := lt_max_of_lt_left ha
  have hq : 0 < max 1 h := lt_max_of_lt_left zero_lt_one
  have hq' : max S.t₀ h ≤ S.t₀ * max 1 h := by
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_right ha.le (le_max_left _ _)
    exact (le_max_right _ _).trans (le_mul_of_one_le_left hq.le h₀)
  have hz : 1 ≤ T/max S.t₀ h := (one_le_div hp).mpr (max_le hT hh)
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (by norm_num) hz) ?_
  rw [← mul_div_assoc,div_le_div_iff₀ hq hp]
  linarith only [mul_le_mul_of_nonneg_left hq' ht.le]

lemma exit_log_pow {a L U x : ℝ} {k : ℕ} (ha : 0 < a) (hk : 1 ≤ k)
    (hL : 0 ≤ L) (hx : 1 ≤ x) (hu : 0 ≤ U) (h : U ≤ L+Real.log x) :
    U^k ≤ (L + (k:ℝ)/a)^k * x^a := by
  have hx' := zero_lt_one.trans_le hx
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hk
  have hp : 1 ≤ x^(a/k) := Real.one_le_rpow hx (by positivity)
  have hl := Real.log_le_sub_one_of_pos (show 0 < x^(a/k) by positivity)
  rw [Real.log_rpow hx'] at hl
  have hu' : Real.log x ≤ (k:ℝ)/a * x^(a/k) := by
    calc
      _ = (k:ℝ)/a * (a/k * Real.log x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hh : U ≤ (L + (k:ℝ)/a) * x^(a/k) := by
    rw [add_mul]
    exact h.trans (add_le_add (le_mul_of_one_le_right hL hp) hu')
  refine (pow_le_pow_left₀ hu hh k).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hx'.le,div_mul_cancel₀ _ hk'.ne']

end TetrominoDeposition.Shells.Interior
