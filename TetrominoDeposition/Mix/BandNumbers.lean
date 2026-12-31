/-
Le Chen. Proof of L:exit-band, first part: the two bounds on the square
of a height at a ring, and the iteration of the two inequalities over small time steps. Book,
Chapter 12. The upper bound is centred at r s, not at the mean, so the sites need not share a
law.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace TetrominoDeposition.Mix

/-- At a ring the square grows by at most the reward and the squares of the neighbours. -/
lemma ring_upper {r : ℝ} (z a b : ℝ) :
    max (z + r) (max a b) ^ 2 ≤ z ^ 2 + 2 * r * z + r ^ 2 + a ^ 2 + b ^ 2 := by
  rcases max_cases (z + r) (max a b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · nlinarith [sq_nonneg a, sq_nonneg b]
  · rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · nlinarith [sq_nonneg (z + r), sq_nonneg b]
    · nlinarith [sq_nonneg (z + r), sq_nonneg a]

/-- At a ring the square loses at most the square of the height itself. -/
lemma ring_lower {r : ℝ} (hr : 0 ≤ r) (y m : ℝ) :
    r ^ 2 + 2 * r * y ≤ max (y + r) m ^ 2 := by
  have h := le_max_left (y + r) m
  nlinarith [sq_nonneg (max (y + r) m - r), mul_nonneg hr (sub_nonneg.mpr h)]

/-- The upper inequality, iterated. The bound is the same for all sites. -/
lemma iterate_upper {w : ℤ → ℕ → ℝ} {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (h0 : ∀ i, w i 0 ≤ 0)
    (m : ℕ) (step : ∀ i, ∀ k < m, w i (k+1) ≤ w i k + δ * (c + w (i-1) k + w (i+1) k)) :
    ∀ k ≤ m, ∀ i, w i k ≤ c * ((Real.exp (2 * (k * δ)) - 1) / 2) := by
  have H : ∀ k ≤ m, ∀ i, w i k ≤ c * (((1 + 2 * δ) ^ k - 1) / 2) := by
    intro k
    induction k with
    | zero => intro _ i; simpa using h0 i
    | succ k ih =>
      intro hk i
      have h := ih (by omega)
      have h1 := mul_le_mul_of_nonneg_left (add_le_add (h (i-1)) (h (i+1))) hδ
      calc w i (k+1) ≤ _ := step i k (by omega)
        _ ≤ _ := by rw [pow_succ]; nlinarith [h i]
  intro k hk i
  refine (H k hk i).trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h1 : (1 + 2 * δ) ^ k ≤ Real.exp (2 * δ) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * δ)]) k
  rw [← Real.exp_natCast_mul, show (k : ℝ) * (2 * δ) = 2 * (k * δ) by ring] at h1
  linarith

/-- The lower inequality, iterated at one site. -/
lemma iterate_lower {v : ℕ → ℝ} {δ c : ℝ} (hδ : δ ≤ 1) (hc : 0 ≤ c) (h0 : 0 ≤ v 0)
    (m : ℕ) (step : ∀ k < m, v k + δ * (c - v k) ≤ v (k+1)) :
    ∀ k ≤ m, c * (1 - Real.exp (-(k * δ))) ≤ v k := by
  have H : ∀ k ≤ m, c * (1 - (1 - δ) ^ k) ≤ v k := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      have h := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr hδ)
      refine le_trans ?_ (step k (by omega))
      rw [pow_succ]; nlinarith
  intro k hk
  refine (mul_le_mul_of_nonneg_left ?_ hc).trans (H k hk)
  have h1 : (1 - δ) ^ k ≤ Real.exp (-δ) ^ k :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ) (by linarith [Real.add_one_le_exp (-δ)]) k
  rw [← Real.exp_natCast_mul, show (k : ℝ) * -δ = -(k * δ) by ring] at h1
  linarith

end TetrominoDeposition.Mix
