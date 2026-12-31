/-
Le Chen. Two numerical bounds for the good event: a polynomial against an exponential, with
constants chosen after the polynomial.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

lemma log_three {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- A large power beats a constant. -/
lemma exp_small {A : ℝ} (hA : 0 < A) : ∃ p : ℝ, 0 ≤ p ∧ A*Real.exp (-p) ≤ 1/16 := by
  refine ⟨16*A,by positivity,?_⟩
  have h := Real.add_one_le_exp (16*A)
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma small_poly {A c : ℝ} (hA : 0 < A) (hc : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ N l : ℝ, 3 ≤ N → 0 ≤ l → C*Real.log N ≤ l → A*N^2*l^3*Real.exp (-(c*l)) ≤ 1/16 := by
  let D : ℝ := 48/c^3
  have hD : 0 < D := by positivity
  obtain ⟨p,hp,hs⟩ := exp_small (mul_pos hA hD)
  refine ⟨max 1 (2/c*(2+p)),le_max_left _ _,fun N l hN hl h => ?_⟩
  have hlog := log_three hN
  have h₁ : l^3*Real.exp (-(c*l/2)) ≤ D := by
    have := Real.pow_div_factorial_le_exp (c*l/2) (by positivity) 3
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    calc l^3 = D*((c*l/2)^3/(Nat.factorial 3:ℕ)) := by
          simp only [D,Nat.factorial]
          push_cast
          field_simp
          ring
      _ ≤ _ := by gcongr
  have h₂ : N^2*Real.exp (-(c*l/2)) ≤ Real.exp (-p) := by
    have e : N^2 = Real.exp (2*Real.log N) := by
      rw [two_mul,Real.exp_add,Real.exp_log (by linarith),sq]
    rw [e,← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₃ : 2/c*(2+p)*Real.log N ≤ l :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans h
    have h₄ : (2+p)*Real.log N ≤ c*l/2 := by
      calc (2+p)*Real.log N = c/2*(2/c*(2+p)*Real.log N) := by field_simp
        _ ≤ c/2*l := by gcongr
        _ = _ := by ring
    nlinarith
  calc A*N^2*l^3*Real.exp (-(c*l)) =
        A*(l^3*Real.exp (-(c*l/2)))*(N^2*Real.exp (-(c*l/2))) := by
        rw [show -(c*l) = -(c*l/2)+-(c*l/2) by ring,Real.exp_add]
        ring
    _ ≤ A*D*Real.exp (-p) := by gcongr
    _ ≤ 1/16 := hs

lemma small_power {A Λ : ℝ} (hA : 0 < A) (hΛ : 1 ≤ Λ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ x r : ℝ, 3 ≤ x → C*Real.log x ≤ r → 1 ≤ r/Λ ∧ A*x^4*Real.exp (-(r/Λ)) ≤ 1/16 := by
  obtain ⟨p,hp,hs⟩ := exp_small hA
  have hΛ₀ : 0 < Λ := by linarith
  refine ⟨Λ*(4+p),by nlinarith,fun x r hx h => ?_⟩
  have hlog := log_three hx
  have h₁ : (4+p)*Real.log x ≤ r/Λ := by
    rw [le_div_iff₀ hΛ₀]
    linarith
  refine ⟨by nlinarith,?_⟩
  have e : x^4 = Real.exp (4*Real.log x) := by
    rw [← Real.exp_log (show 0 < x by linarith),← Real.exp_natCast_mul,Real.log_exp]
    norm_num
  calc A*x^4*Real.exp (-(r/Λ)) = A*Real.exp (4*Real.log x+-(r/Λ)) := by
        rw [Real.exp_add,← e]
        ring
    _ ≤ A*Real.exp (-p) := by
        gcongr
        nlinarith
    _ ≤ 1/16 := hs

end TetrominoDeposition.Mix
