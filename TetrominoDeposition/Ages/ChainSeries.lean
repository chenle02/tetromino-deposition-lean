/-
Le Chen. The cost of joining pieces with signed changes of box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CrossBudgetSum
public import TetrominoDeposition.Ages.RealPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

lemma chain_nat_summable : Summable (fun n : ℕ => Real.exp ((n:ℝ) * (-1/2))) :=
  Real.summable_exp_nat_mul_iff.mpr (by norm_num)

def chainCost : ℝ :=
  Real.exp 7 * (∑' n : ℕ, Real.exp ((n:ℝ) * (-1/2))) * crossSum (1/4)

lemma chainCost_pos : 0 < chainCost :=
  mul_pos (mul_pos (Real.exp_pos _)
    (chain_nat_summable.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)))
    (crossSum_pos (by norm_num))

/-- For a fixed score level n, summing the signed box changes costs
crossSum (1/4). The remaining weight in n is geometric. -/
lemma chain_series {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Set Ω} {S : ℕ → ℤ → Set Ω} {M z : ℝ} (hM : 0 ≤ M)
    (hd : ∀ᵐ ω ∂P, ω ∈ A → ∃ n j, ω ∈ S n j)
    (hs : ∀ (n : ℕ) (j : ℤ), P.real (S n j) ≤
      (M * Real.exp (-(z - (n:ℝ) - 2 + |(j:ℝ)|/4)/2)) * (Real.exp 6 * Real.exp (-(n:ℝ)))) :
    P.real A ≤ (M * chainCost) * Real.exp (-z/2) := by
  let B := M * Real.exp (-z/2) * Real.exp 7
  let T (n : ℕ) := ⋃ j, S n j
  have hc : ∀ᵐ ω ∂P, ω ∈ A → ∃ n, ω ∈ T n := by
    filter_upwards [hd] with ω h hω
    obtain ⟨n, j, hj⟩ := h hω
    exact ⟨n, mem_iUnion.mpr ⟨j, hj⟩⟩
  have ht (n : ℕ) : P.real (T n) ≤ B * Real.exp ((n:ℝ) * (-1/2)) * crossSum (1/4) := by
    let b := B * Real.exp ((n:ℝ) * (-1/2))
    have hb : 0 ≤ b := by unfold b B; positivity
    have hu (j : ℤ) : P.real (S n j) ≤
        b * Real.exp (-((1/4) * (0-0 + |(j:ℝ)|/2))) := by
      apply (hs n j).trans_eq
      simp only [b, B, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    obtain ⟨hsm, hle⟩ := cross_series_rate (k := 1/4) (a := 0) (z := 0)
      (S := fun j => P.real (S n j)) (by norm_num) hb le_rfl
      (fun _ => measureReal_nonneg) hu
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
    refine le_trans ?_ hle
    exact real_cover (A := S n) (Eventually.of_forall fun _ h => mem_iUnion.mp h)
      (fun _ => le_rfl) hsm.hasSum
  have hh := (chain_nat_summable.hasSum.mul_left B).mul_right (crossSum (1/4))
  exact (real_cover (A := T) hc ht hh).trans_eq (by unfold chainCost B; ring)

/-- A single linear penalty makes every positive length cost at most one half. -/
lemma chainCost_decay : ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k →
    chainCost^k * Real.exp (-(k*D)/2) ≤ 1/2 := by
  let D := 4 * chainCost
  have hD : 0 < D := mul_pos (by norm_num) chainCost_pos
  have he : chainCost * Real.exp (-D/2) ≤ 1/2 := by
    rw [show -D/2 = -(D/2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    unfold D
    linarith only [Real.add_one_le_exp (4 * chainCost / 2)]
  refine ⟨D, hD, fun k hk => ?_⟩
  rw [show -(k*D)/2 = (k:ℝ) * (-D/2) by ring, Real.exp_natCast_mul, ← mul_pow]
  exact (pow_le_of_le_one (mul_nonneg chainCost_pos.le (Real.exp_pos _).le)
    (he.trans (by norm_num)) (by omega)).trans he

end TetrominoDeposition.Ages.Diagram
