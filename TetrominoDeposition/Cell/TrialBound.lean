/-
Le Chen. A stopped change of Bernoulli retention probabilities. For the fixed-fraction meeting
bound, Chapter 13. Finite trial representation.
-/
module

public import TetrominoDeposition.Cell.RetentionTarget
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.Retention

variable {δ : ℝ} {x : State} {L : List Rule} {l : List Trial}

lemma advance_bound (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hx : 0 ≤ x.density ∧ x.density ≤ 4) (e : Rule) (b : Bool) :
    0 ≤ (advance δ e x b).density ∧ (advance δ e x b).density ≤ 4 := by
  simp only [advance]
  by_cases h : active e x = true
  · rw [ite_eq_left h]
    have hu : x.density < 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have hl : 0 ≤ (if b then 1+δ else 1-δ) := by split <;> linarith
    have hh : (if b then 1+δ else 1-δ) ≤ 2 := by split <;> linarith
    exact ⟨mul_nonneg hx.1 hl,(mul_le_mul hu.le hh hl (by norm_num)).trans (by norm_num)⟩
  · rw [ite_eq_right h]
    exact hx

lemma run_bound (hd : 0 ≤ δ) (hd' : δ ≤ 1) (a : Bool) (L : List Rule) (l : List Trial)
    (hx : 0 ≤ x.density ∧ x.density ≤ 4) :
    0 ≤ (run δ a L x l).density ∧ (run δ a L x l).density ≤ 4 := by
  induction L generalizing l x with
  | nil => exact hx
  | cons e L ih =>
    cases l with
    | nil => exact hx
    | cons b l => exact ih l (advance_bound hd hd' hx e _)

lemma frozen (δ : ℝ) (a : Bool) (L : List Rule) (l : List Trial) (hx : 2 ≤ x.density) :
    (run δ a L x l).density = x.density := by
  induction L generalizing l x with
  | nil => rfl
  | cons e L ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have he (i : Bool) : (advance δ e x i).density = x.density := by
        simp [advance,active,not_lt.mpr hx]
      rw [run,ih l (by rw [he]; exact hx),he]

end TetrominoDeposition.Cell.Retention
