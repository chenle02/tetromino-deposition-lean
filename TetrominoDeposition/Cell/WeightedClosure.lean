/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.UpperDeviation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma common_rate {a b c t : ℝ} (ha : 0 < a) (hbc : c ≤ b) (ht : 0 ≤ t) :
    a * Real.exp (-b * t) ≤ a * Real.exp (-c * t) :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hbc) ht)) ha.le

/-- Weighted blocks and exponential deviation at any real time at least one,
for either directional score and any interacting mark law on the line. -/
theorem weightedDeviation.{u} : WeightedDeviation.{u} := by
  intro μ _ hμ S _ P _ N B h side u
  refine ⟨fun _ hη => weighted_block h hμ side u hη,?_⟩
  intro ε hε
  obtain ⟨A,a,hA,ha,hl⟩ := lower_deviation h side u ε hε
  obtain ⟨C,c,hC,hc,hu⟩ := upper_deviation h hμ side u ε hε
  refine ⟨A+C,min a c,add_pos hA hC,lt_min ha hc,?_⟩
  intro z t ht
  rw [add_mul]
  refine le_trans ?_ (add_le_add ((hl z t ht).trans (common_rate hA (min_le_left a c) t.coe_nonneg))
    ((hu z t ht).trans (common_rate hC (min_le_right a c) t.coe_nonneg)))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω he
  change ε < |scoreFromZero N B side u z t ω / (t:ℝ) - lineSpeed P N B side u| at he
  simp only [mem_union,mem_ofPred_eq]
  rcases lt_abs.mp he with hlt|hlt
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

end TetrominoDeposition.Cell
