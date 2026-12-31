/-
Le Chen. Steps A and B joined: for blocks of m units and every large N there are N
scores of positive probability with mean at least (v + b) m whose probabilities multiply to at
least exp(−N(m I(1.002 b) + E)); and E is at most ε b² m once m is at least a constant times
b^(−4). Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTops
public import TetrominoDeposition.Cell.PowerReturnScores
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open Rate

universe u

/-- The loss of one block against the gain. -/
theorem loss_small (K : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ m : ℕ, C₂ * b^(-(4:ℝ)) ≤ m → 1 ≤ m ∧ loss K m ≤ ε * b^2 * m := by
  have hA : (0:ℝ) < 110 * ((K:ℝ)+1)^2 := by positivity
  have o := (isLittleO_pow_exp_pos_mul_atTop (k := 4) hε).bound (inv_pos.2 hA)
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 o
  refine ⟨(max x₀ 1)^2,one_le_pow₀ (le_max_right _ _),fun b hb hb1 m hm => ?_⟩
  have hC : (1:ℝ) ≤ (max x₀ 1)^2 := one_le_pow₀ (le_max_right _ _)
  have hb4 : 0 < b^4 := by positivity
  have hpow : b^(-(4:ℝ)) = (b^4)⁻¹ := by
    rw [Real.rpow_neg hb.le]; congr 1; exact_mod_cast Real.rpow_natCast b 4
  have h₁ : (max x₀ 1)^2 ≤ b^4 * m := by
    rw [hpow, ← div_eq_mul_inv, div_le_iff₀ hb4] at hm
    linarith
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hCm : (max x₀ 1)^2 ≤ (m:ℝ) := h₁.trans (mul_le_of_le_one_left hm0 (pow_le_one₀ hb.le hb1))
  have hm1 : (1:ℝ) ≤ m := hC.trans hCm
  refine ⟨by exact_mod_cast hm1,?_⟩
  obtain ⟨x,hx⟩ : ∃ x, x = Real.sqrt m := ⟨_,rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.sqrt_nonneg _
  have hxx : x^2 = m := by rw [hx, Real.sq_sqrt hm0]
  have hxx₀ : max x₀ 1 ≤ x := by rw [hx]; exact Real.le_sqrt_of_sq_le hCm
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hxx₀
  have hbx : 1 ≤ b^2 * x := by
    have : 1 ≤ (b^2 * x)^2 := by
      calc (1:ℝ) ≤ b^4 * m := hC.trans h₁
        _ = (b^2 * x)^2 := by rw [← hxx]; ring
    nlinarith [mul_nonneg (sq_nonneg b) hx0]
  have hxm : x ≤ b^2 * m := by
    calc x = 1 * x := (one_mul x).symm
      _ ≤ (b^2 * x) * x := mul_le_mul_of_nonneg_right hbx hx0
      _ = b^2 * m := by rw [← hxx]; ring
  have hexp : x^4 ≤ (110 * ((K:ℝ)+1)^2)⁻¹ * Real.exp (ε * x) := by
    have a := hx₀ x ((le_max_left _ _).trans hxx₀)
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at a
  have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hprod : 2 * (8*((K*m:ℕ):ℝ)+3) * (4*((K*m:ℕ):ℝ)+1) ≤ Real.exp (ε * x) := by
    have a : 8*((K*m:ℕ):ℝ)+3 ≤ 11 * (((K:ℝ)+1) * m) := by push_cast; nlinarith
    have c : 4*((K*m:ℕ):ℝ)+1 ≤ 5 * (((K:ℝ)+1) * m) := by push_cast; nlinarith
    calc 2 * (8*((K*m:ℕ):ℝ)+3) * (4*((K*m:ℕ):ℝ)+1)
        ≤ 2 * (11 * (((K:ℝ)+1) * m)) * (5 * (((K:ℝ)+1) * m)) := by gcongr
      _ = (110 * ((K:ℝ)+1)^2) * x^4 := by rw [← hxx]; ring
      _ ≤ (110 * ((K:ℝ)+1)^2) * ((110 * ((K:ℝ)+1)^2)⁻¹ * Real.exp (ε * x)) :=
          mul_le_mul_of_nonneg_left hexp hA.le
      _ = Real.exp (ε * x) := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  have hl : loss K m ≤ ε * x := (Real.log_le_iff_le_exp (by positivity)).2 hprod
  calc loss K m ≤ ε * x := hl
    _ ≤ ε * (b^2 * m) := mul_le_mul_of_nonneg_left hxm hε.le
    _ = ε * b^2 * m := by ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {I : ℝ → ℝ}

/-- The largest tilt, and the depth constant of the return. They depend on the
rate only. -/
def tiltMax (I : ℝ → ℝ) : ℝ := I 2 + 2

def returnDepth (I : ℝ → ℝ) : ℕ := depthConst (tiltMax I)

/-- Steps A and B. -/
theorem blocks_chosen (hI : RateBasics.{u} α I) (h : MarkedClocks α P N B) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1/2) {m : ℕ} (hm : 1 ≤ m) (hE : loss (returnDepth I) m ≤ m) {n : ℕ}
    (hn : 4000 * (returnDepth I : ℝ) ≤ b * n) :
    ∃ s : Fin n → ℕ, (∀ j, s j ≤ 4*(returnDepth I*m) ∧
        0 < scoreProb P N B (returnDepth I) m (s j)) ∧
      n * ((velocity P N (marks ∘ B) 0 + b) * m) ≤ ∑ j, (s j : ℝ) ∧
      Real.exp (-(n * (m * I (1.002*b) + loss (returnDepth I) m))) ≤
        ∏ j, scoreProb P N B (returnDepth I) m (s j) := by
  have hI2 : 0 ≤ I 2 := by
    have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 (zero_le_two (α := ℝ))) zero_le_two
    rwa [hI.2.1] at this
  have ht : 0 ≤ tiltMax I := by unfold tiltMax; linarith
  refine scores_chosen (t := tiltMax I) (J₂ := I 2) (scoreProb_nonneg _ _) (scoreProb_le_one _ _)
    hb hb1 hm hE hI2 le_rfl (fun θ h0 h1 => top_exists hI h hm h0 h1 (by linarith))
    (top_exists hI h hm ht le_rfl zero_lt_two) n ?_
  have := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) m)
  rw [show depthConst (tiltMax I) = returnDepth I from rfl]
  push_cast
  linarith

end Return

end TetrominoDeposition.Cell
