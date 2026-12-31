/-
Le Chen. The chances of the tests of one level against its scale.
The level J has the radius 2^(L+9J). Its tests are the routes in the box below it and at most 9J
range tests. No probability enters here.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

variable {om : ℝ}

/-- A scale that is smaller by at most 2^12 costs at most the factor 2^12 in the power. -/
lemma scale_shift (h0 : 0 < om) (h1 : om < 1) {N k : ℕ} (h : N ≤ k + 12) :
    (2:ℝ) ^ ((N:ℝ) * (1 - om)) ≤ 4096 * ((2:ℝ) ^ k) ^ (1 - om) := by
  have e : (4096:ℝ) = (2:ℝ) ^ (12:ℝ) := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, e, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h' : (N:ℝ) ≤ k + 12 := by exact_mod_cast h
  nlinarith

lemma scale_le (h0 : 0 < om) (N : ℕ) : (2:ℝ) ^ ((N:ℝ) * (1 - om)) ≤ 2 ^ N := by
  rw [← Real.rpow_natCast (2:ℝ) N]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- The index of a scale is small against the exponential of any multiple of its power. -/
lemma index_absorb (h1 : om < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, (N:ℝ) ≤ M * Real.exp (δ * (2:ℝ) ^ ((N:ℝ) * (1 - om))) := by
  have hl := Real.log_pos (one_lt_two (α := ℝ))
  have hκ : 0 < 1 - om := by linarith
  have hp : 0 < δ * (Real.log 2 * (1 - om)) := by positivity
  refine ⟨1 / (δ * (Real.log 2 * (1 - om))),by positivity,fun N => ?_⟩
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp]
  have g1 : Real.log 2 * ((N:ℝ) * (1 - om)) + 1 ≤ (2:ℝ) ^ ((N:ℝ) * (1 - om)) := by
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.add_one_le_exp _
  have g2 := Real.add_one_le_exp (δ * (2:ℝ) ^ ((N:ℝ) * (1 - om)))
  have g3 := mul_le_mul_of_nonneg_left g1 hδ.le
  calc (N:ℝ) * (δ * (Real.log 2 * (1 - om))) = δ * (Real.log 2 * ((N:ℝ) * (1 - om))) := by ring
    _ ≤ _ := by linarith

/-- The chances of the level J+1 together. -/
theorem level_numbers (h0 : 0 < om) (h1 : om < 1) {Cr cr : ℝ} (hC : 0 < Cr) (hc : 0 < cr) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ L J : ℕ,
      18 * (2 * (2:ℝ) ^ (L + 9*J) + 1) * Real.exp (-3 * (2:ℝ) ^ (L + 9*J)) +
        (9 * J : ℕ) * (Cr * Real.exp (-(cr / 4096 *
          (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om))))) ≤
      C * Real.exp (-(c * (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)))) := by
  obtain ⟨M,hM,abs⟩ := index_absorb h1 (δ := cr / 8192) (by positivity)
  refine ⟨54 + Cr * M,min (1/256) (cr/8192),by nlinarith [mul_pos hC hM],by positivity,
    fun L J => ?_⟩
  have hP := scale_le h0 (L + 9 * (J+1))
  have hN := abs (L + 9 * (J+1))
  have hP0 : 0 < (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)) := by positivity
  have e1 : (2:ℝ) ^ (L + 9 * (J+1)) = 512 * 2 ^ (L + 9*J) := by
    rw [show L + 9 * (J+1) = 9 + (L + 9*J) by ring, pow_add]
    norm_num
  rw [e1] at hP
  have hr : (1:ℝ) ≤ 2 ^ (L + 9*J) := one_le_pow₀ one_le_two
  have hJ : ((9 * J : ℕ) : ℝ) ≤ (L + 9 * (J+1) : ℕ) := by exact_mod_cast (by omega)
  generalize (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om)) = P at *
  generalize (2:ℝ) ^ (L + 9*J) = r at *
  generalize ((L + 9 * (J+1) : ℕ) : ℝ) = N at *
  generalize ((9 * J : ℕ) : ℝ) = j at *
  have hm1 : min (1/256) (cr/8192) * P ≤ 1/256 * P :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hP0.le
  have hm2 : min (1/256) (cr/8192) * P ≤ cr/8192 * P :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hP0.le
  have t1 : 18 * (2 * r + 1) * Real.exp (-3 * r) ≤
      54 * Real.exp (-(min (1/256) (cr/8192) * P)) := by
    have g1 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have g2 : Real.exp r * Real.exp (-3 * r) ≤ Real.exp (-(min (1/256) (cr/8192) * P)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ 54 * (Real.exp r * Real.exp (-3 * r)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ _ := by linarith
  have t2 : j * (Cr * Real.exp (-(cr/4096 * P))) ≤
      Cr * M * Real.exp (-(min (1/256) (cr/8192) * P)) := by
    calc _ ≤ (M * Real.exp (cr/8192 * P)) * (Cr * Real.exp (-(cr/4096 * P))) :=
          mul_le_mul_of_nonneg_right (hJ.trans hN) (by positivity)
      _ = Cr * M * Real.exp (-(cr/8192 * P)) := by
          rw [show -(cr/8192 * P) = cr/8192 * P + -(cr/4096 * P) by ring, Real.exp_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  rw [add_mul]
  exact add_le_add t1 t2

end TetrominoDeposition.Mix
