/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.MaxCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {side : EndFixed} {b T : ℕ} {i x y z : ℤ}
  {u θ p : ℝ} {s t a : Time}

lemma interval_cut_input (hn : good n) (hd : exactDepth n) (m : Marks)
    (u : ℝ) (hb : 0 < b) (T : ℕ) (t : Time) :
    let X := scores n m
    ∃ i : ℤ, stopped n m T ∈ reached .input b T i ∧
      intervalMax .input u b (t+T) 0 X ≤
        intervalMax .input u b T 0 X + intervalMax .input u b t i (laterScores T X) := by
  rw [add_comm t]
  obtain ⟨j,hj⟩ := peak_column (scores n m) .input u (T+t) hb
  have h := winning_leg hn hd m (initialWindow (T+t)) j .input u
  obtain ⟨z,d,a,he,hl,hp⟩ := leg.cut (s:=T) (t:=t) h hn
  obtain ⟨i,k,rfl⟩ := column_exists hb z
  refine ⟨i,enter_past (j:=j) (k:=k) he hn,?_⟩
  have h₁ := (he.to_input (v:=initialWindow T) hn hd).trans (col_le_zero _ .input u T j)
  have h₂ := col_le_interval (laterScores T (scores n m)) .input u t k i
  simp only [laterScores,move_initial] at h₂
  exact hj.le.trans (hp.trans (add_le_add h₁ ((hl.to_input (v:=spanWindow T t) hn hd).trans h₂)))

lemma interval_cut (hn : good n) (hd : exactDepth n) (m : Marks)
    (side : EndFixed) (u : ℝ) (hb : 0 < b) (T : ℕ) (t : Time) :
    let r : Scored := ((n,m),scores n m)
    let A := endRecord side T t r
    let B := restRecord side T t r
    ∃ i : ℤ, A.1 ∈ reached side b T i ∧ intervalMax side u b (t+T) 0 r.2 ≤
        intervalMax side u b T 0 A.2 + intervalMax side u b t i B.2 := by
  cases side
  · simpa only [endRecord,restRecord,pastRecord,nextRecord,intervalMax,past_score]
      using interval_cut_output hn hd m u hb T t
  · simpa only [endRecord,restRecord,pastRecord,nextRecord,intervalMax,past_score]
      using interval_cut_input hn hd m u hb T t

end TetrominoDeposition.Cell
