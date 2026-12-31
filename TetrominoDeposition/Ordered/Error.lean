module

public import TetrominoDeposition.Ordered.Products

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n L H d ε η c M S D R C q θ γ : ℝ} {m b J : ℕ}

/-- With the growth exponent fixed last, the three terms in the bulk
bound cost at most 7, 2 and 7 after factoring out the negative power. -/
lemma bulk_bound {Z : ℝ} (hn : 1 ≤ n) (hg : 0 < γ) (hd : 4*γ ≤ d)
    (hθ : 1 < θ) (hS : 0 ≤ S) (hS' : S ≤ n^γ)
    (hz : Z ≤ 7 * n^(-d/2)) (hp : θ^J ≤ n^(d/4))
    (he : Real.exp (-((1-θ⁻¹)/4) * J) ≤ n^(-4*γ)) :
    bulkError J θ S Z ≤ 16 * n^(-γ) := by
  let E := Real.exp (-((1-θ⁻¹)/4) * J)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have h1 : Z ≤ 7 * n^(-γ) :=
    hz.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
      (by linarith : -d/2 ≤ -γ)) (by norm_num))
  have h2 : E * S^2 ≤ n^(-γ) := by
    have hx : S^2 ≤ n^(γ+γ) := by
      rw [sq, Real.rpow_add (zero_lt_one.trans_le hn)]
      exact mul_self_le_mul_self hS hS'
    exact lowered_product hn hE he hx (by linarith)
  have h3 : E * (θ^J * Z) ≤ 7 * n^(-γ) := by
    have ht : 0 ≤ θ^J := pow_nonneg (zero_le_one.trans hθ.le) _
    have hy : θ^J * Z ≤ 7 * n^(-γ) := by
      apply (mul_le_mul_of_nonneg_left hz ht).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (lowered_product hn ht hp le_rfl (by linarith)) (by norm_num)
    apply (mul_le_mul_of_nonneg_left hy hE).trans
    have hu : E ≤ 1 := he.trans ((Real.rpow_le_rpow_of_exponent_le hn (by linarith : -4*γ ≤ 0)).trans_eq (Real.rpow_zero _))
    exact mul_le_of_le_one_left (by have := zero_lt_one.trans_le hn; positivity) hu
  change Z + E * (2 * S^2 + θ^J * Z) ≤ _
  linarith

end TetrominoDeposition.Ordered
