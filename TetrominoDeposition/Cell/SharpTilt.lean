/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.OutwardPrice
public import TetrominoDeposition.Cell.RealMeanBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma price_speed (h : MarkedClocks α P N B) {u w : ℝ} (hle : u ≤ w) :
    velocity P N (marks ∘ B) w ≤ velocity P N (marks ∘ B) u + (α:ℝ)*(w-u) := by
  have hi := cell_inputs h
  refine (ratio_lub hi .output w 0).2 ?_
  rintro _ ⟨t,ht,rfl⟩
  apply (div_le_iff₀ (show 0 < (t:ℝ) from ht)).mpr
  have hm := price_mean h t hle
  dsimp only at hm
  unfold velocity
  linarith [mean_below_speed hi .output u 0 t]

lemma price_abs (h : MarkedClocks α P N B) (u w : ℝ) :
    velocity P N (marks ∘ B) u - velocity P N (marks ∘ B) w ≤ (α:ℝ) * |u-w| := by
  rcases le_total w u with hl | hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith [price_speed h hl]
  · have he := price_speed h (neg_le_neg hl)
    rw [cell_even h,cell_even h] at he
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith

lemma sharp_tilt (h : MarkedClocks α P N B) (u w : ℝ) :
    |velocity P N (marks ∘ B) u - velocity P N (marks ∘ B) w| ≤ (α:ℝ) * |u-w| := by
  apply abs_le.mpr
  have ht := price_abs h w u
  rw [abs_sub_comm w] at ht
  exact ⟨by linarith,price_abs h u w⟩

end TetrominoDeposition.Cell
