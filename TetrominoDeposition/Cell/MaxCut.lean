/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.LegCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {side : EndFixed} {b T : ℕ} {i x y z : ℤ}
  {u θ p : ℝ} {s t a : Time}

lemma col_le_interval (X : ScoreField) (side : EndFixed) (u : ℝ) (t : Time)
    (k : Fin b) (i : ℤ) :
    (X (column b i k) (initialWindow t) side u).1 ≤ intervalMax side u b t i X :=
  le_sitePeak k.isLt (fun j => (X (column b i j) (initialWindow t) side u).1)

lemma col_le_zero (X : ScoreField) (side : EndFixed) (u : ℝ) (t : Time)
    (k : Fin b) :
    (X k (initialWindow t) side u).1 ≤ intervalMax side u b t 0 X := by
  simpa only [column,zero_mul,add_zero] using col_le_interval X side u t k 0

lemma peak_column (X : ScoreField) (side : EndFixed) (u : ℝ) (t : Time) (hb : 0 < b) :
    ∃ j : Fin b, intervalMax side u b t 0 X = (X j (initialWindow t) side u).1 := by
  obtain ⟨j,hj,he⟩ := sitePeak_eq hb fun j => (X (column b 0 j) (initialWindow t) side u).1
  refine ⟨⟨j,hj⟩,?_⟩
  exact he.trans (by simp [column])

lemma interval_cut_output (hn : good n) (hd : exactDepth n) (m : Marks)
    (u : ℝ) (hb : 0 < b) (T : ℕ) (t : Time) :
    let X := scores n m
    ∃ i : ℤ, resumeAt t (n,m) ∈ reached .output b T i ∧
      intervalMax .output u b (t+T) 0 X ≤
        intervalMax .output u b T 0 (laterScores t X) + intervalMax .output u b t i X := by
  obtain ⟨j,hj⟩ := peak_column (scores n m) .output u (t+T) hb
  have h := winning_leg hn hd m (initialWindow (t+T)) j .output u
  obtain ⟨z,d,a,he,hl,hp⟩ := leg.cut (s:=t) (t:=T) h hn
  obtain ⟨i,k,rfl⟩ := column_exists hb z
  refine ⟨i,enter_future (j:=j) (k:=k) hl hn,?_⟩
  have h₁ := (he.to_output (v:=initialWindow t) hn hd).trans
    (col_le_interval _ .output u t k i)
  have h₂ := col_le_zero (laterScores t (scores n m)) .output u T j
  simp only [laterScores,move_initial] at h₂
  exact hj.le.trans (hp.trans ((add_le_add h₁
    ((hl.to_output (v:=spanWindow t T) hn hd).trans h₂)).trans_eq (add_comm _ _)))

end TetrominoDeposition.Cell
