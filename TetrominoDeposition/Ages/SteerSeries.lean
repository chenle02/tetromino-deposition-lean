/-
Le Chen. A geometric budget for the remaining steering levels. Book, Chapter 14.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

/-- At level i, charge the cubic cost with geometric decay starting at i. -/
def steerSeries (θ : ℝ) (i : ℕ) : ℝ :=
  ∑' j : ℕ, ((↑(i+j) : ℝ)+1)^3 * ((2:ℝ)^(-θ))^j

variable {θ : ℝ}

private lemma shift_cube (q : ℝ) (hq : 0 < q) (i j : ℕ) :
    (↑(j+(i+1)) : ℝ)^3 * q^(j+(i+1)) * (q^(i+1))⁻¹ = ((↑(i+j) : ℝ)+1)^3 * q^j := by
  rw [pow_add q, mul_assoc, mul_assoc (q^j), mul_inv_cancel₀ (pow_ne_zero _ hq.ne'), mul_one,
    show j+(i+1) = i+j+1 by omega, Nat.cast_add (i+j) 1, Nat.cast_one]

lemma steerSeries_summable (hθ : 0 < θ) (i : ℕ) :
    Summable (fun j : ℕ => ((↑(i+j) : ℝ)+1)^3 * ((2:ℝ)^(-θ))^j) := by
  let q := (2:ℝ)^(-θ)
  have hq : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq' : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ)
  have hs : Summable (fun n : ℕ => (n:ℝ)^3 * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 hq'
  have ht := (summable_nat_add_iff (i+1)).mpr hs
  exact (ht.mul_right (q^(i+1))⁻¹).congr (shift_cube q hq i)

lemma steerSeries_step (hθ : 0 < θ) (i : ℕ) :
    steerSeries θ i = ((i:ℝ)+1)^3 + (2:ℝ)^(-θ) * steerSeries θ (i+1) := by
  unfold steerSeries
  rw [(steerSeries_summable hθ i).tsum_eq_zero_add, Nat.add_zero, pow_zero, mul_one,
    ← (steerSeries_summable hθ (i+1)).tsum_mul_left]
  refine congrArg (_ + ·) (tsum_congr fun j => ?_)
  rw [show i+(j+1) = i+1+j by omega, pow_succ' ((2:ℝ)^(-θ)) j, mul_left_comm]

lemma steerSeries_ge (hθ : 0 < θ) (i : ℕ) : ((i:ℝ)+1)^3 ≤ steerSeries θ i := by
  rw [steerSeries_step hθ i]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))

lemma steerSeries_pos (hθ : 0 < θ) (i : ℕ) : 0 < steerSeries θ i :=
  lt_of_lt_of_le (by positivity) (steerSeries_ge hθ i)

end TetrominoDeposition.Ages.Diagram
