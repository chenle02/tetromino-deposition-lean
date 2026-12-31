module

public import TetrominoDeposition.Ordered.Tuning

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n L H d ε η c M S D R C q θ γ : ℝ} {m b J : ℕ}

lemma block_lower (hb : 0 < b) (hm : 10*b ≤ m) :
    (m : ℝ) ≤ (4*b : ℝ) * (m / (2*b) : ℕ) := by
  have h : m < 2*b*(m / (2*b)+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at h
  have h' : m ≤ 4 * (b * (m / (2*b))) := by omega
  rw [mul_assoc]
  exact_mod_cast h'

lemma boost (hn : 1 ≤ n) (hup : (m : ℝ) ≤ H * Real.log n)
    (ht : 1 < θ) (htH : (θ-1) * H ≤ d/4) (b : ℕ) :
    θ ^ (m / (2*b)) ≤ n ^ (d/4) := by
  have hθ := zero_lt_one.trans ht
  have h1 := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hθ)
    (Nat.cast_nonneg (α := ℝ) (m/(2*b)))
  have h2 := mul_le_mul_of_nonneg_left
    ((show ((m/(2*b) : ℕ) : ℝ) ≤ m by exact_mod_cast Nat.div_le_self m (2*b)).trans hup)
    (sub_nonneg.mpr ht.le)
  have h3 := mul_le_mul_of_nonneg_right htH (Real.log_nonneg hn)
  calc
    _ = Real.exp (Real.log θ * (m/(2*b) : ℕ)) := by rw [Real.exp_mul_natCast, Real.exp_log hθ]
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn)]
      exact Real.exp_le_exp.mpr (by linarith)

lemma saving (hn : 1 ≤ n) (hl : L * Real.log n ≤ m) (hb : 0 < b)
    (hm : 10*b ≤ m) (ht : 1 < θ) (hg : 4*γ*(4*b) ≤ (1-θ⁻¹)/4 * L) :
    Real.exp (-((1 - θ⁻¹)/4) * (m/(2*b) : ℕ)) ≤ n ^ (-4*γ) := by
  let J := m/(2*b)
  have hδ : 0 ≤ (1 - θ⁻¹)/4 :=
    div_nonneg (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ ht).le) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left (hl.trans (block_lower hb hm)) hδ
  have h2 := mul_le_mul_of_nonneg_right hg (Real.log_nonneg hn)
  have h3 : 4*γ*(Real.log n) ≤ (1 - θ⁻¹)/4 * J := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 * b by positivity)
    dsimp only [J]
    linarith
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn)]
  apply Real.exp_le_exp.mpr
  change -((1-θ⁻¹)/4) * J ≤ _
  linarith

end TetrominoDeposition.Ordered
