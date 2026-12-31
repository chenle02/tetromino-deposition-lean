/-
Le Chen. Growth from the concave recursion B_{n+1} − B_n ≤ C B_n^(1−1/j). Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FlatIncrementsTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.FlatIncrements

/-- v + D v^(1−1/j) ≤ (v^(1/j) + D/j)^j for v > 0, by Bernoulli. -/
lemma step_le {j : ℕ} (hj : 1 ≤ j) {D v : ℝ} (hD : 0 ≤ D) (hv : 0 < v) :
    v + D * v ^ (1 - (j:ℝ)⁻¹) ≤ (v ^ (j:ℝ)⁻¹ + D / j) ^ j := by
  have hj0 : j ≠ 0 := by omega
  have hjr : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
  set x := v ^ (j:ℝ)⁻¹ with hx
  have xpos : 0 < x := Real.rpow_pos_of_pos hv _
  have xj : x ^ j = v := Real.rpow_inv_natCast_pow hv.le hj0
  have hvp : v ^ (1 - (j:ℝ)⁻¹) = v / x := by
    rw [Real.rpow_sub hv, Real.rpow_one]
  rw [hvp]
  have hb := one_add_mul_le_pow (a := D / (j * x)) (by
    have : 0 ≤ D / (j * x) := by positivity
    linarith) j
  have e : (x + D / j) ^ j = x ^ j * (1 + D / (j * x)) ^ j := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e, xj]
  calc v + D * (v / x) = v * (1 + j * (D / (j * x))) := by field_simp
    _ ≤ v * (1 + D / (j * x)) ^ j := by gcongr

/-- From V_{n+1} ≤ V_n + D V_n^(1−1/j) with V_n ≥ 1 for n ≥ 1, the
growth is at most n^j with a constant depending only on V₁, D and j. -/
lemma growth {j : ℕ} (hj : 1 ≤ j) {D : ℝ} (hD : 0 ≤ D) {V : ℕ → ℝ}
    (hpos : ∀ n, 1 ≤ n → 1 ≤ V n)
    (hrec : ∀ n, 1 ≤ n → V (n+1) ≤ V n + D * V n ^ (1 - (j:ℝ)⁻¹)) :
    ∀ n, 1 ≤ n → V n ≤ (V 1 ^ (j:ℝ)⁻¹ + D / j) ^ j * (n:ℝ) ^ j := by
  have hj0 : j ≠ 0 := by omega
  have hjr : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have hy : ∀ n, 1 ≤ n → V (n+1) ^ (j:ℝ)⁻¹ ≤ V n ^ (j:ℝ)⁻¹ + D / j := by
    intro n hn
    have h0 : 0 < V n := by linarith [hpos n hn]
    have h := (hrec n hn).trans (step_le hj hD h0)
    have hs : 0 ≤ V n ^ (j:ℝ)⁻¹ + D / j :=
      add_nonneg (Real.rpow_nonneg h0.le _) (div_nonneg hD hjr.le)
    calc V (n+1) ^ (j:ℝ)⁻¹ ≤ ((V n ^ (j:ℝ)⁻¹ + D / j) ^ j) ^ (j:ℝ)⁻¹ :=
          Real.rpow_le_rpow (by linarith [hpos (n+1) (by omega)]) h (by positivity)
      _ = V n ^ (j:ℝ)⁻¹ + D / j := Real.pow_rpow_inv_natCast hs hj0
  have hlin : ∀ n, 1 ≤ n → V n ^ (j:ℝ)⁻¹ ≤ V 1 ^ (j:ℝ)⁻¹ + ((n:ℝ) - 1) * (D / j) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have := hy n hn
      push_cast
      linarith
  intro n hn
  have h1 : 0 ≤ V 1 ^ (j:ℝ)⁻¹ := Real.rpow_nonneg (by linarith [hpos 1 le_rfl]) _
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hVn : 0 ≤ V n := by linarith [hpos n hn]
  have key : V n ^ (j:ℝ)⁻¹ ≤ (V 1 ^ (j:ℝ)⁻¹ + D / j) * n := by
    have hDj : 0 ≤ D / j := by positivity
    have := hlin n hn
    nlinarith
  calc V n = (V n ^ (j:ℝ)⁻¹) ^ j := (Real.rpow_inv_natCast_pow hVn hj0).symm
    _ ≤ ((V 1 ^ (j:ℝ)⁻¹ + D / j) * n) ^ j :=
        pow_le_pow_left₀ (by positivity) key j
    _ = (V 1 ^ (j:ℝ)⁻¹ + D / j) ^ j * (n:ℝ) ^ j := mul_pow _ _ _

end TetrominoDeposition.Cell.FlatIncrements
