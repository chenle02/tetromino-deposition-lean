/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.InputMaxCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {side : EndFixed} {b T : ℕ} {i x y z : ℤ}
  {u θ p : ℝ} {s t a : Time}

lemma interval_product (hn : good n) (hd : exactDepth n) (m : Marks)
    (side : EndFixed) (u : ℝ) (hθ : 0 < θ) (hb : 0 < b) (T : ℕ) (t : Time) :
    let r : Scored := ((n,m),scores n m)
    let A := endRecord side T t r
    let B := restRecord side T t r
    ∃ i : ℤ, intervalExp side u θ b T (t+T) 0 r.2 ≤
        charge side u θ b T i A * intervalExp side u θ b T t i B.2 := by
  obtain ⟨i,hi,he⟩ := interval_cut hn hd m side u hb T t
  refine ⟨i,?_⟩
  rw [charge,indicator_of_mem hi,intervalExp,intervalExp,intervalExp,←Real.exp_add,
    Real.exp_le_exp,←add_div,←mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hθ.le) (by positivity)

end TetrominoDeposition.Cell
