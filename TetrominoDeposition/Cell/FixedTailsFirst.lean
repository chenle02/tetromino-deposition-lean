/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsRisk
public import TetrominoDeposition.Cell.FixedTailsRescale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

universe u

lemma first {α : unitInterval} (hα : 0 < (α:ℝ)) (ha : PhysicalAllowance.{u} α) :
    FirstFlatTails.{u} α := by
  obtain ⟨η,A,c,C,hη,_,hc,hC,H⟩ := ha
  refine ⟨η,c/4,max (4*C) (2*Real.exp c),hη,by positivity,by positivity,?_⟩
  intro Ω _ P _ N M hm v d t h K ht hh₀ hh₁ hK htst s hs y z _
  have hd : 0 < d := Real.sqrt_pos.mpr hα
  have hh : 0 < h := pos_of_mul_pos_right hh₀ hd.le
  have hk : 0 < K := pos_of_mul_pos_right (zero_lt_one.trans_le hK) hd.le
  refine rescale (by norm_num : (0:ℝ) < 4) hc (risk_two _ _ _ _ _) ?_
  intro hz
  have hz' : 1 ≤ z/4 := (one_le_div (by norm_num : (0:ℝ) < 4)).mpr hz
  obtain ⟨hu,hl⟩ := (H Ω P N M hm t h K ht hh₀ hh₁ hK htst).2 (z/4) hz'
  have hy := hu y y le_rfl (by rw [sub_self]; exact (div_pos hk hh).le)
  have hw := high_bound hm hs hh y hy
  have h' := risk_bound hm hh (mul_nonneg (zero_le_one.trans hz') hk.le) y hw (hl s hs y)
  rw [show 4*(z/4*K) = z*K by ring,← mul_assoc] at h'
  exact h'

end FixedTails

end TetrominoDeposition.Cell
