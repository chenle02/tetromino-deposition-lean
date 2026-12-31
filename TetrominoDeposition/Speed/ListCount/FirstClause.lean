/-
Le Chen. ListCount: single-step facts for `follow` and the
centre distance bound.
-/
module

public import TetrominoDeposition.Speed.ListCountTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed
namespace ListCount

/-- Equation for `follow` at a successor index. -/
lemma follow_succ (ρ : ℝ) (z : ℕ → ℝ) (i : ℕ) :
    follow ρ z (i + 1) =
      if ρ < |z (i + 1) - ρ * (follow ρ z i : ℝ)| then round (z (i + 1) / ρ)
        else follow ρ z i := by
  rw [follow]

/-- Distance from `z` to the nearest rounded centre is at most `ρ / 2`. -/
lemma abs_sub_round_half {ρ : ℝ} (hρ : 0 < ρ) (b : ℝ) :
    |b - ρ * ((round (b / ρ) : ℤ) : ℝ)| ≤ ρ / 2 := by
  have hround := abs_sub_round (b / ρ)
  have hmul := mul_le_mul_of_nonneg_left hround hρ.le
  have heq : b - ρ * ((round (b / ρ) : ℤ) : ℝ) =
      ρ * (b / ρ - ((round (b / ρ) : ℤ) : ℝ)) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hρ]
  linarith

/-- At every index the sequence is within `ρ` of its centre. -/
lemma abs_sub_follow_le {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → ℝ} (hz0 : z 0 = 0) :
    ∀ i : ℕ, |z i - ρ * (follow ρ z i : ℝ)| ≤ ρ := by
  intro i
  induction i with
  | zero =>
      simp [follow, hz0, hρ.le]
  | succ i _ =>
      rw [follow_succ]
      split_ifs with h
      · exact (abs_sub_round_half hρ (z (i + 1))).trans (by linarith)
      · exact not_lt.mp h

/-- If the centre changes at step `i`, the distance test was exceeded. -/
lemma test_lt_of_change {ρ : ℝ} (z : ℕ → ℝ) {i : ℕ}
    (hne : follow ρ z (i + 1) ≠ follow ρ z i) :
    ρ < |z (i + 1) - ρ * (follow ρ z i : ℝ)| := by
  by_contra h
  have hle : |z (i + 1) - ρ * (follow ρ z i : ℝ)| ≤ ρ := le_of_not_gt h
  rw [follow_succ, ite_eq_right (not_lt.mpr hle)] at hne
  exact hne rfl

/-- If the centre changes at step `i`, the new centre is the rounded value. -/
lemma follow_eq_round_of_change {ρ : ℝ} (z : ℕ → ℝ) {i : ℕ}
    (hne : follow ρ z (i + 1) ≠ follow ρ z i) :
    follow ρ z (i + 1) = round (z (i + 1) / ρ) := by
  have hlt := test_lt_of_change z hne
  rw [follow_succ, ite_eq_left hlt]

/-- Immediately after a change step, the distance is at most `ρ / 2`. -/
lemma abs_sub_follow_le_half_of_change {ρ : ℝ} (hρ : 0 < ρ) (z : ℕ → ℝ) {i : ℕ}
    (hne : follow ρ z (i + 1) ≠ follow ρ z i) :
    |z (i + 1) - ρ * (follow ρ z (i + 1) : ℝ)| ≤ ρ / 2 := by
  rw [follow_eq_round_of_change z hne]
  exact abs_sub_round_half hρ (z (i + 1))

end ListCount
end TetrominoDeposition.Speed
