/-
Le Chen. T:line-variance, assembly at the type. Book, Chapter 1.
-/
module

public import TetrominoDeposition.LineVariance.AssemblyTarget

set_option autoImplicit false

open Filter

namespace TetrominoDeposition.LineVariance

/-- Combine the project inputs at a common universe. G3 supplies the same
fixed-time limit to A2 and B5. C15 also uses the lower bound from A2. -/
public theorem lineVarianceAssembly.{u} : LineVarianceAssembly.{u} := by
  intro finite model lower upper transfer meeting race words assign paired
    supply gaps spacing prices sum finish
  have logLower : LogarithmicLower.{u} := lower.line transfer
  have linear : LinearUpper.{u} := by
    intro μ _ Ω _ P _ N B h t
    apply le_of_tendsto (transfer μ Ω P N B h t)
    -- At widths at least 1380², B5's count error is at most t, even at t = 0.
    filter_upwards [eventually_ge_atTop (1380 ^ 2 : ℕ)] with i hi
    have width : (1380 : ℝ) ^ 2 ≤ ((i + 9 : ℕ) : ℝ) := by
      exact_mod_cast hi.trans (Nat.le_add_right i 9)
    have err : 1380 ^ 2 * (t : ℝ) / ((i + 9 : ℕ) : ℝ) ≤ (t : ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_comm (t : ℝ)]
      exact mul_le_mul_of_nonneg_right width t.coe_nonneg
    refine (upper (i + 9) (Nat.le_add_left 9 i) μ t).2.2.2.2.trans ?_
    linarith only [err, t.coe_nonneg]
  have hinge := (supply model race words assign paired).2
  have price := prices model hinge gaps spacing
  exact ⟨finite, logLower, linear, finish model meeting sum price logLower⟩

end TetrominoDeposition.LineVariance
