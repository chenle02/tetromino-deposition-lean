/- Le Chen. X3. Each insertion retains a competing score at the other missing site. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Floor

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

lemma placed (h : Regular D) (hr : Ranges D z) (he : ↑u ≤ combined (update D j) b i) :
    u + height D (dest (update D j) b i) ≤ first D b j := by
  have hl := first_least h b j (dest (update D j) b i)
  rw [hr.2.1] at hl
  rw [← WithBot.coe_le_coe (α := ℝ), WithBot.coe_add]
  exact (add_le_add_left (he.trans (shifted _ _ _)) _).trans hl

lemma left_at (h : Regular D) (hr : Ranges D z)
    (he : (update D j).A i = ↑u) (hl : (update D j).B i + ↑b < ↑u) :
    u + height D (i-1) ≤ first D b j := by
  have hF : combined (update D j) b i = ↑u := by
    rw [combined,he,max_eq_left hl.le]
  have hd : dest (update D j) b i = i-1 := by
    simp [dest,label,hF,he,hl.not_gt]
  have ht := placed h hr hF.ge
  rwa [hd] at ht

lemma right_at (h : Regular D) (hr : Ranges D z)
    (he : (update D j).B i + ↑b = ↑w) (hl : (update D j).A i < ↑w) :
    w + height D i ≤ first D b j := by
  have hF : combined (update D j) b i = ↑w := by
    rw [combined,he,max_eq_right hl.le]
  have hd : dest (update D j) b i = i := by simp [dest,label,hF,he,hl]
  have ht := placed h hr hF.ge
  rwa [hd] at ht

lemma comparisons (h : Regular D) (hr : Ranges D z) (hb : boundary D b z)
    (hu : D.A z = ↑u) (hw : D.B (z+1) + ↑b = ↑w) :
    (u+1) + height D (missingRight z u w).site ≤ first D b z ∧
    (w+1) + height D (missingLeft z u w).site ≤ first D b (z+1) := by
  have hl := hb.1
  have hg := hb.2
  rw [hu] at hl
  rw [hw] at hg
  have hl' : D.B z + (↑(1:ℝ) : WithBot ℝ) + ↑b < ↑(u+1) := by
    rw [add_right_comm,WithBot.coe_add]
    exact WithBot.add_lt_add_right WithBot.coe_ne_bot hl
  have hg' : D.A (z+1) + (↑(1:ℝ) : WithBot ℝ) < ↑(w+1) := by
    rw [WithBot.coe_add]
    exact WithBot.add_lt_add_right WithBot.coe_ne_bot hg
  have he : D.B (z+1) + (↑(1:ℝ) : WithBot ℝ) + ↑b = ↑(w+1) := by
    rw [add_right_comm,hw,WithBot.coe_add]
  constructor
  · simp only [missingRight]
    split
    · apply left_at h hr (i := z)
      · simp [update,launch,hu,WithBot.coe_add]
      · simpa [update,launch] using hl'
    next hh =>
      have lt : w < u+1 := by linarith
      have eq : (update D z).A (z+1) = ↑(u+1) := by
        have lt' := hg.trans (WithBot.coe_lt_coe.mpr lt)
        simp only [update,launch,show z+1 ≠ z by omega,ite_false,or_true,ite_true,hu,← WithBot.coe_add,max_eq_right lt'.le]
      have le : (update D z).B (z+1) + ↑b < ↑(u+1) := by
        simp only [update,launch,show z+1 ≠ z by omega,ite_false,or_true,ite_true]
        rw [← max_add_add_right,hw]
        exact max_lt (WithBot.coe_lt_coe.mpr lt) hl'
      simpa using left_at h hr eq le
  · simp only [missingLeft]
    split
    · apply right_at h hr (i := z+1)
      · simpa [update,launch] using he
      · simpa [update,launch] using hg'
    next hh =>
      have lt : u < w+1 := by linarith
      apply right_at h hr (i := z)
      · simp only [update,launch,show z ≠ z+1 by omega,ite_false,show z+1-1=z by omega,
          eq_self,true_or,ite_true]
        rw [← max_add_add_right,he,max_eq_right (hl.le.trans (WithBot.coe_le_coe.mpr lt.le))]
      · simp only [update,launch,show z ≠ z+1 by omega,ite_false,show z+1-1=z by omega,
          eq_self,true_or,ite_true,hu]
        exact max_lt (WithBot.coe_lt_coe.mpr lt) hg'

end TetrominoDeposition.Sh.Vacancy.Bounds
