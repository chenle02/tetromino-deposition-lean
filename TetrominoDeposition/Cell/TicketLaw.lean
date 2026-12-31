/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.TripleLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

def bitMass (ρ : unitInterval) (b : Bool) : ℝ := if b then ρ else 1 - (ρ:ℝ)

lemma bitMass_nonneg (ρ : unitInterval) (b : Bool) : 0 ≤ bitMass ρ b := by
  cases b
  · exact sub_nonneg.mpr ρ.2.2
  · exact ρ.2.1

lemma rate_pos (ha : 0 < α) : 0 < matchRate α := by
  unfold matchRate
  split
  · norm_num
  · rename_i h
    have hl : (α:ℝ) < 1 := show α < 1 from lt_of_le_of_ne le_top h
    exact half_pos (lt_min (show (0:ℝ) < α from ha) (sub_pos.mpr hl))

lemma rate_le (α : unitInterval) : matchRate α ≤ 1/2 := by
  unfold matchRate
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_right ((min_le_left _ _).trans α.2.2) (by norm_num)

lemma allowedMarks.bound (h : allowedMarks α β O) (hb : β = 0 ∨ (β:ℝ) = 1/2) (z : Slot) :
    matchRate α ≤ bitMass α (O.1.2 z) * bitMass β (O.2 z) := by
  have hβ : (1:ℝ)/2 ≤ bitMass β (O.2 z) := by
    rcases hb with rfl|hb
    · rw [h.2 rfl z]; norm_num [bitMass]
    · unfold bitMass; split <;> linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hβ (bitMass_nonneg _ _))
  rw [← div_eq_mul_one_div,matchRate]
  split
  · rename_i ha
    rw [h.1 ha z,ha]
    simp [bitMass]
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold bitMass
    split
    · exact min_le_left _ _
    · exact min_le_right _ _

lemma triple_integral (α β δ : unitInterval) (e d : Bool) :
    (∫ b, matchFactor e d b ∂tripleLaw α β δ) =
      1 - (1 - Real.exp (-1)) * (bitMass α e * bitMass β d) * (δ:ℝ) := by
  unfold tripleLaw
  rw [integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite]
  cases e <;> cases d <;>
    simp only [integral_bernoulliMeasure,smul_eq_mul,bitMass,matchFactor] <;>
    norm_num <;> ring

end TetrominoDeposition.Cell
