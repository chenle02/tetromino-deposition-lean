/-
Le Chen. Uniform counts and score allowances at every steering level. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerGridError
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {c C V : ℝ}

/-- Choose a count multiplier for the variance bound, then choose a
linear score allowance for the union over all intervals of one level. -/
lemma steer_grid_params (hc : 0 < c) (hC : 0 < C) (hV : 0 < V) :
    ∃ J : ℕ, ∃ L : ℝ, 1 ≤ L ∧ ∀ i : ℕ, 1 ≤ steerCount J i ∧
      2 ≤ c*steerCount J i/2 ∧ ∀ w R : ℝ, 0 < w → c*steerCount J i*w/4 ≤ R →
        steerCount J i*C*Real.exp (-c*(L*((i:ℝ)+1))) +
          ((C*w)^2 + steerCount J i*(V*w)^2)/R^2 ≤ 1/(48*((i:ℝ)+1)*(i+2)) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (max (4/c) ((3072*(C^2+V^2)+c^2)/c^2))
  have hJ₁ := (div_le_iff₀ hc).mp ((le_max_left _ _).trans hJ)
  have hJ₂ := (div_le_iff₀ (pow_pos hc 2)).mp ((le_max_right _ _).trans hJ)
  have hJ' : 1 ≤ (J:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hc 2)
    linarith only [hJ₂, sq_nonneg C, pow_pos hV 2]
  have hJV : 3072*(C^2+V^2) ≤ c^2*J := by linarith only [hJ₂, sq_nonneg c]
  let L := max 1 ((1+4608*J*C)/c)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 1+4608*J*C ≤ L*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hLc : 1 ≤ c*L := by
    linarith only [hL', mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hC.le]
  have hLJ : 4608*J*C ≤ c*L := by linarith only [hL']
  refine ⟨J,L,hL,fun i => ?_⟩
  have ht : 1 ≤ (i:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hij : (J:ℝ) ≤ steerCount J i := by
    rw [steerCount_cast]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ ht)
  have hn := hJ'.trans hij
  refine ⟨by exact_mod_cast hn, ?_, ?_⟩
  · linarith only [hJ₁, mul_le_mul_of_nonneg_left hij hc.le]
  intro w R hw hR
  rw [steerCount_cast] at hn hR ⊢
  rw [show (i:ℝ)+2 = (i:ℝ)+1+1 by linarith]
  exact steer_grid_error hc ht hw hn hJV hLc hLJ hR

end TetrominoDeposition.Ages.Diagram
