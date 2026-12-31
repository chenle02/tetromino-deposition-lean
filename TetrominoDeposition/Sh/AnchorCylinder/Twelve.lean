/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.SectionBound

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Exit

variable {Q : Box} {m : ℕ}

/-- Choose twelve equal groups of pieces. One comparison per group
keeps the scales at Q.r, exactly as in the target. -/
def origin (Q : Box) (j : Fin 12) : ℝ := low Q + j.val*Q.r

def group (m : ℕ) (i : Fin (12*m)) : Fin 12 :=
  ⟨i.val / m,Nat.div_lt_of_lt_mul (i.isLt.trans_eq (Nat.mul_comm 12 m))⟩

lemma length (Q : Box) (m : ℕ) : step Q (12*m) = Q.r/m := by
  simp only [step,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_div_mul_left _ _ (by norm_num : (12:ℝ) ≠ 0)]

lemma placement (hr : 0 < Q.r) (hm : 0 < m) (i : Fin (12*m)) :
    origin Q (group m i) ≤ start Q (12*m) i ∧
    start Q (12*m) i + Q.r/m ≤ origin Q (group m i) + Q.r := by
  have h₁ : ((i.val / m : ℕ) : ℝ)*m ≤ i.val := by exact_mod_cast Nat.div_mul_le_self i.val m
  have h₂ : (i.val:ℝ)+1 ≤ (((i.val / m : ℕ) : ℝ)+1)*m := by
    have hx : i.val < (i.val / m + 1)*m :=
      (Nat.lt_div_mul_add hm).trans_eq (Nat.succ_mul (i.val / m) m).symm
    exact_mod_cast Nat.succ_le_of_lt hx
  have h : (0:ℝ) < m := by positivity
  have h₃ := mul_le_mul_of_nonneg_right h₁ (div_pos hr h).le
  have h₄ := mul_le_mul_of_nonneg_right h₂ (div_pos hr h).le
  rw [mul_assoc,mul_div_cancel₀ _ h.ne'] at h₃ h₄
  unfold origin group start edge left low
  simp only [length]
  constructor <;> linarith only [h₃,h₄]

lemma contained (hr : 0 < Q.r) (j : Fin 12) :
    low Q ≤ origin Q j ∧ origin Q j + Q.r ≤ high Q := by
  have hj : (j.val:ℝ)+1 ≤ 12 := by exact_mod_cast (show j.val+1 ≤ 12 from j.isLt)
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  unfold origin low high
  linarith only [mul_le_mul_of_nonneg_right hj hr.le]

end Exit

end TetrominoDeposition.Sh.AnchorCylinder
