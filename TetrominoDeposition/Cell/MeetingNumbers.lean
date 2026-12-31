/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MeetingEstimate
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

variable {p : ParentHistory} {x : TrialField}

variable {η : ℝ}

lemma time_saving {k : ℝ} (hk : 0 < k) : Real.exp (-k/2) ≤ 2/k := by
  rw [neg_div,Real.exp_neg,inv_eq_one_div]
  exact (one_div_le_one_div_of_le (half_pos hk) (show k/2 ≤ Real.exp (k/2) by
    linarith [Real.add_one_le_exp (k/2)])).trans_eq (by field_simp)

lemma age_cost {k : ℝ} (hk : 0 < k) (hm : 1 ≤ m) (hb : 0 ≤ b) :
    1/k ≤ (m:ℝ)*(1+b)^2/k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hm'
    (one_le_pow₀ (by linarith))) hk.le

lemma small_rate_cost {k : ℝ} (ha : 0 < α) (hk : 0 < k) (hm : 1 ≤ m)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hs : matchRate α * k < 16*(1+b)) :
    1 ≤ meetingConstant α * (η + (m:ℝ)*(1+b)^2/k) := by
  have hc := rate_pos ha
  have hc' := rate_le α
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hw : matchRate α ^ 2 * k ≤ 16 * ((m:ℝ)*(1+b)^2) := by
    have h₁ : matchRate α ^ 2 ≤ matchRate α := by nlinarith
    have h₂ : 1+b ≤ (1+b)^2 := by nlinarith
    have h₃ : (1+b)^2 ≤ (m:ℝ)*(1+b)^2 := le_mul_of_one_le_left (sq_nonneg _) hm'
    linarith [mul_le_mul_of_nonneg_right h₁ hk.le]
  have he : matchRate α ^ 2 ≤ 16 * ((m:ℝ)*(1+b)^2/k) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hk).mpr hw
  rw [meetingConstant,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hc 2)]
  linarith [pow_pos hc 2]

lemma large_rate_cost {k p : ℝ} (ha : 0 < α) (hk : 0 < k) (hm : 1 ≤ m)
    (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hf : 3/4*p ≤ Real.exp (-k/2) +
      ((m:ℝ)*(96*(16*(1+b)/(matchRate α*k))^2*k) + 5*η)) :
    p ≤ meetingConstant α * (η + (m:ℝ)*(1+b)^2/k) := by
  have hc := rate_pos ha
  have hc' := rate_le α
  let x := (m:ℝ)*(1+b)^2/k
  have hx : 0 ≤ x := by unfold x; positivity
  have hw : (m:ℝ)*(96*(16*(1+b)/(matchRate α*k))^2*k) = 24576*x/(matchRate α)^2 := by
    unfold x
    field_simp
    ring
  rw [hw] at hf
  have he : Real.exp (-k/2) ≤ 2*x := by
    refine (time_saving hk).trans ?_
    rw [show (2:ℝ)/k = 2*(1/k) by ring]
    exact mul_le_mul_of_nonneg_left (age_cost hk hm hb) (by norm_num)
  have h₀ : matchRate α ^ 2 ≤ 1 := by nlinarith
  have hx' : x ≤ x / (matchRate α)^2 :=
    le_div_self hx (pow_pos hc 2) h₀
  have hη' : η ≤ η / (matchRate α)^2 :=
    le_div_self hη (pow_pos hc 2) h₀
  change p ≤ meetingConstant α * (η + x)
  rw [meetingConstant,div_mul_eq_mul_div,mul_add,add_div,mul_div_assoc,mul_div_assoc]
  rw [mul_div_assoc] at hf
  linarith

end TetrominoDeposition.Cell
