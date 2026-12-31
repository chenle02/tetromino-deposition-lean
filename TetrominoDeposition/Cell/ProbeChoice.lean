/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.Probe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {side : EndFixed} {w : Window}
  {z x y i q : ℤ} {u v : ℝ} {p : ℤ × ℤ}

lemma exact_probe (hn : good n) :
    probe w x y q (n,b) ∧ ¬probe w x y (q+1) (n,b) ↔
      passage n b w.val.1 w.val.2 x y = ↑q := by
  rw [probe_iff hn,probe_iff hn,passage_coe hn w.property]
  constructor
  · rintro ⟨⟨a,ha,hq⟩,hne⟩
    have hub : ∀ r ∈ weightsAt n b w.val.1 w.val.2 x y, r ≤ q :=
      fun r hr => le_of_not_gt fun h => hne ⟨r,hr,by omega⟩
    exact ⟨(hq.antisymm (hub a ha)) ▸ ha,fun _ hr => hub _ hr⟩
  · rintro ⟨hq,hub⟩
    exact ⟨⟨q,hq,le_rfl⟩,fun ⟨a,ha,h⟩ => (show q < a by omega).not_ge (hub ha)⟩

lemma shift_spike (d x : ℤ) (m : ℕ) : shift d (spike (x+d) m) = spike x m := by
  funext i
  simp [shift,spike]

lemma probe_shift (hn : good n) (d : ℤ) :
    probe w x y q (shift d n,shiftMarks d b) ↔ probe w (x+d) (y+d) q (n,b) := by
  unfold probe
  apply forall_congr'
  intro m
  have h := congrFun (translate_flow reads_raise hn b d w.val.1 (spike (x+d) m) w.val.2) y
  rw [shift_spike] at h
  change (m : ℤ) + q ≤ flow raise (shift d n) (shiftMarks d b) _ (spike x m) _ y ↔ _
  rw [h]
  rfl

def tested (r : Counts × Marks) (z : ℤ) (w : Window) (side : EndFixed) : Set (ℤ × ℤ) :=
  {p | probe w (side.start z p.1) (side.finish z p.1) p.2 r ∧
    ¬probe w (side.start z p.1) (side.finish z p.1) (p.2+1) r}

lemma tested_eq (hn : good n) : tested (n,b) z w side = choices n b z w side := by
  ext p
  exact exact_probe hn

lemma tested_shift (hn : good n) (d : ℤ) :
    tested (shift d n,shiftMarks d b) z w side = tested (n,b) (z+d) w side := by
  ext p
  cases side <;> simp only [tested,mem_ofPred_eq,probe_shift hn,EndFixed.start,EndFixed.finish,
    add_right_comm z p.1 d]

end TetrominoDeposition.Cell
