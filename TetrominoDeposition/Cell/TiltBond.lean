/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.AgeAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

lemma bond_order {n : Counts} (hn : good n) (m : Marks) (t : Time) (z : ℤ)
    (he : u ≤ v) :
    bond (scores n m) (initialWindow t) u z ≤ bond (scores n m) (initialWindow t) v z := by
  let f (u : ℝ) (z : ℤ) := u * (z:ℝ)
  have hm : Monotone (f v - f u) := by
    intro x y hxy
    simp only [Pi.sub_apply,f,← sub_mul]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hxy) (sub_nonneg.mpr he)
  have hi := flow_order hn hm m (show (0:Time) ≤ t from bot_le) (show z ≤ z+1 by omega)
  simp only [Pi.sub_apply,f] at hi
  simp only [bond,scores,← affine_height hn,Int.cast_add,Int.cast_one]
  linarith

omit [IsProbabilityMeasure μ] in
lemma tilt_cost (h : Inputs μ P N M) (t : Time) (z : ℤ) (u : ℝ) :
    let D := fun v ω => bond (sampleScores N M ω) (initialWindow t) v z
    (∫ ω, |D u ω - D 0 ω| ∂P) = |u| := by
  let D := fun v ω => bond (sampleScores N M ω) (initialWindow t) v z
  have he (a b : ℝ) (hab : a ≤ b) :
      (∫ ω, |D b ω - D a ω| ∂P) = b-a := by
    have eq : (fun ω => |D b ω - D a ω|) =ᵐ[P] fun ω => D b ω - D a ω := by
      filter_upwards [search_event h.1] with ω hw
      exact abs_of_nonneg (sub_nonneg.mpr (bond_order hw.1 _ _ _ hab))
    rw [integral_congr_ae eq]
    unfold D
    rw [integral_sub (bond_int h _ _ _) (bond_int h _ _ _),bond_mean h,bond_mean h]
  change (∫ ω, |D u ω - D 0 ω| ∂P) = _
  rcases le_total 0 u with hu|hu
  · rw [he _ _ hu,sub_zero,abs_of_nonneg hu]
  · simp_rw [abs_sub_comm (D u _) (D 0 _)]
    rw [he _ _ hu,zero_sub,abs_of_nonpos hu]

end TetrominoDeposition.Cell
