/-
Le Chen. Paying for a linear number of terminal sites from the search tail. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FullChainPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {B Q c C z : ℝ}

lemma search_card (hB : 0 ≤ B) (F : Finset ℤ)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B) : (F.card:ℝ) ≤ B+1 := by
  rcases F.eq_empty_or_nonempty with he | he
  · rw [he,Finset.card_empty,Nat.cast_zero]
    exact add_nonneg hB zero_le_one
  have hsub : F ⊆ Finset.Icc (F.min' he) (F.max' he) :=
    fun i hi => Finset.mem_Icc.mpr ⟨F.min'_le i hi,F.le_max' i hi⟩
  have hij := F.min'_le _ (F.max'_mem he)
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rw [← Int.cast_natCast,Int.card_Icc_of_le (F.min' he) (F.max' he) (by omega),
    Int.cast_sub,Int.cast_add,Int.cast_one]
  linarith only [hF _ (F.max'_mem he) _ (F.min'_mem he)]

/-- Half the exponent absorbs the polynomial factor. The rest gives the tail in z. -/
lemma search_exp (hc : 0 < c) (hC : 0 < C) (hB : 1 ≤ B) (hz : 1 ≤ z)
    (hcB : 8 ≤ c*B) (hcost : 256*(Q+1)*C ≤ c^2*B) :
    (B*Q+1)*(2*(C*Real.exp (-c*(z*B/4)))) ≤ Real.exp 6 * Real.exp (-z) := by
  let t := c*(z*B/8)
  have hB' := zero_le_one.trans hB
  have h₁ : z ≤ t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hcB (zero_le_one.trans hz)]
  have h₂ : 0 ≤ t := (zero_le_one.trans hz).trans h₁
  have h₃ : c*B/8 ≤ t := by
    unfold t
    linarith only [le_mul_of_one_le_left (mul_nonneg hc.le hB') hz]
  have h₄ : (B*Q+1)*(2*C) ≤ t^2/2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (by positivity : 0 ≤ c*B/8) h₃ 2) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right hcost hB',
      le_mul_of_one_le_left hC.le hB]
  have he : t^2/2 ≤ Real.exp t := by
    simpa only [show (2:ℕ).factorial = 2 from rfl,Nat.cast_ofNat] using
      Real.pow_div_factorial_le_exp _ h₂ 2
  calc
    _ = (B*Q+1)*(2*C) * Real.exp (-c*(z*B/4)) := by ring
    _ ≤ Real.exp t * Real.exp (-c*(z*B/4)) :=
      mul_le_mul_of_nonneg_right (h₄.trans he) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      unfold t at h₁ ⊢
      linarith only [h₁]

end TetrominoDeposition.Ages.Diagram
