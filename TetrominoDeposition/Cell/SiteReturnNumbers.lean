/-
Le Chen. Proof of SiteReturn, the numbers: the slab cut into two multiples of one unit, the
gain b small once h is large, and the sums of the exceptional chances. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabReturnClosure

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Cell

namespace SiteReturn

/-- A slab of m units has a lower part of between u/2 and u. -/
lemma cut_units {m l₀ : ℕ} {u : ℝ} (hl : 1 ≤ l₀) (h₁ : (l₀:ℝ) ≤ u/2)
    (h₂ : u ≤ ((m*l₀ : ℕ) : ℝ)) :
    ∃ m₁ m₂ : ℕ, m₂*l₀ + m₁*l₀ = m*l₀ ∧ u/2 ≤ ((m₂*l₀ : ℕ):ℝ) ∧ ((m₂*l₀ : ℕ):ℝ) ≤ u := by
  have l0 : (0:ℝ) < l₀ := by exact_mod_cast hl
  have u0 : 0 ≤ u / l₀ := div_nonneg (by linarith) l0.le
  have g₁ : (⌊u/l₀⌋₊:ℝ) * l₀ ≤ u := (le_div_iff₀ l0).1 (Nat.floor_le u0)
  have g₂ : u < ((⌊u/l₀⌋₊:ℝ) + 1) * l₀ := (div_lt_iff₀ l0).1 (Nat.lt_floor_add_one _)
  have hm : ⌊u/l₀⌋₊ ≤ m := by
    have : (⌊u/l₀⌋₊:ℝ) * l₀ ≤ m * l₀ := by
      refine g₁.trans (h₂.trans (le_of_eq ?_)); push_cast; ring
    exact_mod_cast le_of_mul_le_mul_right this l0
  refine ⟨m - ⌊u/l₀⌋₊,⌊u/l₀⌋₊,?_,?_,?_⟩
  · rw [← Nat.add_mul, Nat.add_sub_cancel' hm]
  · push_cast; linarith
  · push_cast; exact g₁

/-- The bound ℓ I(b) ≤ C h^(1−η) makes L b small. -/
lemma gain_small {η C c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ h L b ℓ J : ℝ, H ≤ h → 0 < b → L*h ≤ b*ℓ → c*b^2 ≤ J → 0 ≤ ℓ →
      ℓ*J ≤ C * h^(1-η) → L*b ≤ 1 := by
  obtain ⟨H,hH⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hη).eventually_ge_atTop (C/c))
  refine ⟨max 1 H,le_max_left _ _,fun h L b ℓ J hh hb hL hJ hℓ hX => ?_⟩
  have h0 : 0 < h := by linarith [le_max_left 1 H]
  have g := (div_le_iff₀ hc).1 (hH h ((le_max_right _ _).trans hh))
  have p := Real.rpow_pos_of_pos h0 (1-η)
  have e : h^η * h^(1-η) = h := by rw [← Real.rpow_add h0]; simp
  have k₁ : C * h^(1-η) ≤ c * h := by
    calc C * h^(1-η) ≤ h^η * c * h^(1-η) := by gcongr
      _ = c * (h^η * h^(1-η)) := by ring
      _ = c * h := by rw [e]
  have k₂ : c * h * (L*b) ≤ c * h * 1 := by
    calc c * h * (L*b) = c * b * (L*h) := by ring
      _ ≤ c * b * (b*ℓ) := by gcongr
      _ = ℓ * (c*b^2) := by ring
      _ ≤ ℓ * J := by gcongr
      _ ≤ c * h * 1 := by linarith
  exact le_of_mul_le_mul_left k₂ (by positivity)

lemma width_half {w q Z : ℝ} (h₁ : w ≤ q) (h₂ : 1 ≤ q) (h₃ : 6*q ≤ Z) : w + 2 ≤ Z/2 := by
  linarith

lemma width_total {w w' c Z : ℝ} (h₁ : w' ≤ w + c + 1) (h₂ : w + 2 ≤ Z/2) (h₃ : c ≤ Z/8)
    (h₄ : 0 ≤ Z) : w' + 1 ≤ Z := by
  linarith

/-- The number of starts costs a small part of the exponent. -/
lemma starts_cost {X R : ℝ} (hX : 10^5 ≤ X) (hR : R ≤ 2*X^2) :
    R * Real.exp (-(1.75*X)) ≤ Real.exp (-(1.7*X)) := by
  have h := Real.pow_div_factorial_le_exp (X/20) (by linarith) 3
  have h' : R ≤ Real.exp (X/20) := by
    refine hR.trans (le_trans ?_ h)
    norm_num [Nat.factorial]
    nlinarith [sq_nonneg X]
  refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The two parts of the exceptional set. -/
lemma bad_total {X T Z C : ℝ} (hX : 24 ≤ X) (h₁ : Z ≤ X/4) (hT : 2*C ≤ T) (h₂ : Z ≤ T) :
    3 * Real.exp (-(1.7*X)) / Real.exp (-(1.2*X)) + C * Real.exp (-(2*T)) ≤ Real.exp (-Z) := by
  have e₁ : 3 * Real.exp (-(1.7*X)) / Real.exp (-(1.2*X)) =
      3 * Real.exp (-(X/4)) * Real.exp (-(X/4)) := by
    rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]; congr 2; ring
  have e₂ : C * Real.exp (-(2*T)) = C * Real.exp (-T) * Real.exp (-T) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have g₁ : 3 * Real.exp (-(X/4)) ≤ 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (X/4)]
  have g₂ : C * Real.exp (-T) ≤ 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp T]
  have g₃ : Real.exp (-(X/4)) ≤ Real.exp (-Z) := Real.exp_le_exp.2 (by linarith)
  have g₄ : Real.exp (-T) ≤ Real.exp (-Z) := Real.exp_le_exp.2 (by linarith)
  rw [e₁, e₂]
  have q₁ := mul_le_mul_of_nonneg_right g₁ (Real.exp_pos (-(X/4))).le
  have q₂ := mul_le_mul_of_nonneg_right g₂ (Real.exp_pos (-T)).le
  linarith

end SiteReturn

end TetrominoDeposition.Cell
