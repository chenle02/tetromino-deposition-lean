module

public import TetrominoDeposition.Ordered.Factors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace F]

namespace Blocks

def discount (B : Blocks Ω F J b) (θ : ℝ) (a : Fin J → Fin b) (x : Ω) : ℝ :=
  ∏ j, (B.gain θ j (a j) x)⁻¹

lemma discount_pos (B : Blocks Ω F J b) (ht : 1 < θ) (a : Fin J → Fin b) (x : Ω) :
    0 < B.discount θ a x :=
  Finset.prod_pos fun j _ => inv_pos.mpr (lt_of_lt_of_le zero_lt_one (B.one_le_gain ht j (a j) x))

lemma discount_le (B : Blocks Ω F J b) (ht : 1 < θ) (a : Fin J → Fin b) (x : Ω) :
    B.discount θ a x ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro j _
    exact (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (B.one_le_gain ht j (a j) x))).le
  · intro j _
    exact inv_le_one_of_one_le₀ (B.one_le_gain ht _ _ _)

lemma inverse_total (B : Blocks Ω F J b) (θ : ℝ) (j : Fin J) (x : Ω) :
    ∑ k, (B.gain θ j k x)⁻¹ =
      b * θ⁻¹ + (1 - θ⁻¹) * ∑ k, B.miss j k x := by
  have h (k : Fin b) : (B.gain θ j k x)⁻¹ =
      θ⁻¹ + (1 - θ⁻¹) * B.miss j k x := by
    by_cases hk : x ∈ B.trial j k <;> simp [gain, miss, hk]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The average over the independent choices factors exactly. A quarter
of the bJ slots may be misses in any arrangement, even in whole rows. -/
lemma average (B : Blocks Ω F J b) (hb : 0 < b) (ht : 1 < θ) (x : Ω)
    (hx : 4 * (∑ j, ∑ k, B.miss j k x) ≤ (J : ℝ) * b) :
    (∑ a, B.discount θ a x) ≤
      (b : ℝ)^J * Real.exp (-((1 - θ⁻¹)/2) * J) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hp := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le)
  let z (j : Fin J) := ∑ k, (B.gain θ j k x)⁻¹
  have hs : (∑ j, (z j / b - 1)) ≤ -((1 - θ⁻¹)/2) * J := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_le_iff_le_add, div_le_iff₀ hb']
    simp only [z, inverse_total, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx hp,
      mul_nonneg (mul_nonneg hp (Nat.cast_nonneg (α := ℝ) J)) hb'.le]
  calc
    _ = ∏ j, z j := (Fintype.prod_sum (fun j k => (B.gain θ j k x)⁻¹)).symm
    _ ≤ ∏ j, (b : ℝ) * Real.exp (z j / b - 1) := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact Finset.sum_nonneg fun k _ => inv_nonneg.mpr
          (le_trans zero_le_one (B.one_le_gain ht j k x))
      · intro j _
        rw [mul_comm, ← div_le_iff₀ hb']
        simpa only [sub_add_cancel] using Real.add_one_le_exp (z j / b - 1)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)

end Blocks

end TetrominoDeposition.Ordered
