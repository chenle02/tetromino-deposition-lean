module

public import TetrominoDeposition.Cell.DirectionTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.Direction

open Shells.Variables

/-- The inverse relation forces a gap at the test slope M/B. -/
lemma test_gap {v : ℝ → ℝ} {t B M A ε : ℝ}
    (hv : ConvexOn ℝ univ v) (ht : 0 < t) (hB : 0 < B)
    (hM : 4 < M) (hε : 2 * A * ε < 1/4)
    (hi : t * kappa v (1/B) = B) :
    A * (2 * ε * M * B) < t * kappa v ((M/B)/4) := by
  have hM₀ : 0 < M := by linarith
  let a : ℝ := 4/M
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_iff₀ hM₀).2 (by simpa only [one_mul] using hM.le)
  have hx : a * ((M/B)/4) = 1/B := by
    dsimp [a]
    field_simp
  have hc := hv.2 (mem_univ ((M/B)/4)) (mem_univ (0:ℝ))
    ha.le (sub_nonneg.mpr ha₁) (by ring : a + (1-a) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, hx] at hc
  have hκ : kappa v (1/B) ≤ a * kappa v ((M/B)/4) := by
    unfold kappa
    linarith
  have hh := mul_le_mul_of_nonneg_left hκ ht.le
  rw [hi, mul_left_comm t a] at hh
  have hMb : 0 < M*B := mul_pos (by linarith) hB
  have hgap : M*B/4 ≤ t * kappa v ((M/B)/4) := by
    dsimp [a] at hh
    have hr := mul_le_mul_of_nonneg_left hh (show 0 ≤ M/4 by positivity)
    have hcancel : M/4 * (4/M * (t * kappa v ((M/B)/4))) =
        t * kappa v ((M/B)/4) := by field_simp
    rw [hcancel] at hr
    linarith
  exact (by nlinarith [mul_lt_mul_of_pos_right hε hMb] :
    A * (2 * ε * M * B) < M*B/4).trans_le hgap

end TetrominoDeposition.Cell.Direction
