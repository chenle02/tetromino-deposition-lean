/-
Le Chen. Tail constants for starts chosen near a central maximizer. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {c C M t z p : ℝ}

def choiceScale (c C M : ℝ) : ℝ := (tailMomentConstant c (2*C)+1) * (M+4)

def choiceRate (c C M : ℝ) : ℝ := c / choiceScale c C M

def choiceCost (c C M : ℝ) : ℝ :=
  3*C + 2*Real.exp (choiceRate c C M * choiceScale c C M)

lemma choiceScale_lower (c C : ℝ) (hM : 1 ≤ M) : M+4 ≤ choiceScale c C M :=
  le_mul_of_one_le_left (by linarith only [hM])
    (le_add_of_nonneg_left (tailMomentConstant_pos c (2*C)).le)

lemma choiceScale_pos (c C : ℝ) (hM : 1 ≤ M) : 0 < choiceScale c C M :=
  (show 0 < M+4 by linarith only [hM]).trans_le (choiceScale_lower c C hM)

lemma choiceRate_pos (hc : 0 < c) (C : ℝ) (hM : 1 ≤ M) : 0 < choiceRate c C M :=
  div_pos hc (choiceScale_pos c C hM)

lemma choiceCost_pos (c : ℝ) (hC : 0 < C) (M : ℝ) : 0 < choiceCost c C M := by
  unfold choiceCost
  positivity

lemma choiceScale_reward (c C : ℝ) (hM : 1 ≤ M) (ht : 1 ≤ t) :
    t+M ≤ t*choiceScale c C M := by
  have hs := mul_le_mul_of_nonneg_left (choiceScale_lower c C hM) (zero_le_one.trans ht)
  linarith only [hs,ht,le_mul_of_one_le_left (zero_le_one.trans hM) ht]

/-- Two probabilities with a common tail above the chosen scale.
Below that scale their sum is at most two. -/
lemma choice_tail_units (hc : 0 < c) (hC : 0 < C) (hM : 1 ≤ M) (hp : p ≤ 2)
    (ht : ∀ t : ℝ, 1 ≤ t → z = t*choiceScale c C M → p ≤ 3*C*Real.exp (-c*t)) :
    p ≤ choiceCost c C M * Real.exp (-(choiceRate c C M)*z) := by
  by_cases hz : choiceScale c C M ≤ z
  · have hK := choiceScale_pos c C hM
    have h := ht _ ((one_le_div hK).mpr hz) (div_mul_cancel₀ _ hK.ne').symm
    rw [show -c*(z/choiceScale c C M) = -(choiceRate c C M)*z by unfold choiceRate; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2*Real.exp (choiceRate c C M * choiceScale c C M)))
      (Real.exp_pos _).le)
  have he : 0 ≤ choiceRate c C M * choiceScale c C M + -(choiceRate c C M)*z := by
    rw [neg_mul,← sub_eq_add_neg,← mul_sub]
    exact mul_nonneg (choiceRate_pos hc C hM).le (sub_nonneg.mpr (not_le.mp hz).le)
  refine hp.trans ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
    (Real.one_le_exp_iff.mpr he)).trans ?_)
  rw [Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 3*C))
    (Real.exp_pos _).le

end TetrominoDeposition.Ages.Diagram
