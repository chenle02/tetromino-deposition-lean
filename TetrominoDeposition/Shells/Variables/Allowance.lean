/-
Le Chen. Tail budgets at a given dyadic distance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.BandWeights
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

lemma radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

lemma ratio_gap (k j : ℕ) :
    max (radius k / radius j) (radius j / radius k) = radius (gap k j) := by
  have step : ∀ a b : ℕ, a ≤ b →
      radius a / radius b ≤ radius b / radius a ∧
      radius b / radius a = radius (b-a) := by
    intro a b h
    have ha := radius_pos a
    have hb := radius_pos b
    have hab : radius a ≤ radius b := pow_le_pow_right₀ (by norm_num) h
    exact ⟨(div_le_one_of_le₀ hab hb.le).trans (one_le_div ha |>.mpr hab),
      (pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) h).symm⟩
  rcases le_total k j with h|h
  · rw [max_eq_right (step _ _ h).1, (step _ _ h).2, gap, Nat.sub_eq_zero_of_le h, zero_add]
  · rw [max_eq_left (step _ _ h).1, (step _ _ h).2, gap, Nat.sub_eq_zero_of_le h, add_zero]

lemma allowance_eq (ρ Z : ℝ) (I : Band) (j : ℕ) :
    allowance ρ Z I j =
      Z * Real.exp ((gap (level I) j : ℝ) * (Real.log 2 * ρ)) := by
  unfold allowance span
  rw [ratio_gap, Real.rpow_def_of_pos (radius_pos _)]
  simp only [radius, Real.log_pow, mul_assoc]

lemma allowance_lower {ρ Z : ℝ} (hρ : 0 < ρ) (hZ : 1 ≤ Z) (I : Band) (j : ℕ) :
    1 ≤ allowance ρ Z I j := by
  rw [allowance_eq]
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact one_le_mul_of_one_le_of_one_le hZ (Real.one_le_exp_iff.mpr (by positivity))

/-- Choose Z before the shell, the radius and the size. The exponential
in the allowable value pays for the weight at the farthest failure. -/
lemma tail_budget {C c ρ : ℝ} (hC : 0 < C) (hc : 0 < c) (hρ : 0 < ρ) (A : ℝ) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ Z, Z₀ ≤ Z → ∀ I j,
      C * Real.exp (-c * allowance ρ Z I j) *
        Real.exp (A * (2 * (gap (level I) j : ℝ) + 1)) ≤ decay I j / 16 := by
  let b := Real.log 2 * ρ
  have hb : 0 < b := mul_pos (Real.log_pos (by norm_num)) hρ
  let Z₀ := max 1 (max ((Real.log (16*C) + A)/c) ((2*A+1)/(c*b)))
  refine ⟨Z₀, le_max_left _ _, ?_⟩
  intro Z hZ I j
  obtain ⟨hz,ht,hg⟩ := (max_le_iff.mp hZ).imp_right max_le_iff.mp
  have a := (div_le_iff₀ hc).mp ht
  have u := (div_le_iff₀ (mul_pos hc hb)).mp hg
  let k : ℝ := gap (level I) j
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k*b))
    (mul_pos hc (zero_lt_one.trans_le hz)).le
  rw [allowance_eq, le_div_iff₀ (by norm_num : (0:ℝ)<16)]
  rw [show C * Real.exp (-c * (Z * Real.exp (k * b))) * Real.exp (A * (2*k+1)) * 16 =
      16*C * Real.exp (-c * (Z * Real.exp (k*b))) * Real.exp (A * (2*k+1)) by ring]
  rw [← Real.exp_log (mul_pos (by norm_num : (0:ℝ)<16) hC),
    ← Real.exp_add, ← Real.exp_add]
  change Real.exp _ ≤ Real.exp (-k)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left u hk]

end TetrominoDeposition.Shells.Variables
