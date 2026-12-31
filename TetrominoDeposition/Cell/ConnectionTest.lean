/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ConnectingRoute
public import TetrominoDeposition.Cell.RestartClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The test uses only a countable family of height probes. -/
def blocked (t : Time) (x y : ℤ) : Set Catalogue :=
  {r | ¬probe (initialWindow t) x y 0 r}

lemma blocked_meas (t : Time) (x y : ℤ) : MeasurableSet (blocked t x y) :=
  (probe_meas _ _ _ _).compl

lemma probe_shift_time (hn : good n) (b : Marks) (a t : Time) (x y : ℤ) :
    probe (initialWindow t) x y 0 (resumeAt a (n,b)) ↔
      0 ≤ passage n b a (a+t) x y := by
  have hr := resume_routes hn a b
  rw [probe_iff hr.1]
  have he (cs : List ℤ) (q : ℤ) := hr.2 (initialWindow t) y cs x q
  simp only [initialWindow,add_zero] at he
  simp only [weightsAt,mem_ofPred_eq,initialWindow,he]
  constructor
  · rintro ⟨q,⟨cs,h⟩,hq⟩
    rw [← WithBot.coe_zero]
    exact (WithBot.coe_le_coe.mpr hq).trans
      (best_weight hn le_self_add ⟨cs,h⟩)
  · intro hp
    obtain ⟨q,e,cs,hq⟩ := optimal_weight hn le_self_add
      (ne_bot_of_gt ((WithBot.bot_lt_coe (0 : ℤ)).trans_le hp))
    rw [e,← WithBot.coe_zero,WithBot.coe_le_coe] at hp
    exact ⟨q,⟨cs,hq⟩,hp⟩

lemma blocked_shift (hn : good n) (b : Marks) (a t : Time) (x y : ℤ) :
    resumeAt a (n,b) ∈ blocked t x y ↔ passage n b a (a+t) x y < 0 :=
  (not_congr (probe_shift_time hn b a t x y)).trans not_le

lemma blocked_zero (hn : good n) (b : Marks) (t : Time) (x y : ℤ) :
    (n,b) ∈ blocked t x y ↔ passage n b 0 t x y < 0 := by
  have e : resumeAt 0 (n,b) = (n,b) := by
    apply Prod.ext
    · funext i r
      simp [resumeAt,(hn.1 i).1]
    · funext p
      simp [resumeAt,(hn.1 p.1).1]
  simpa only [e,zero_add] using blocked_shift hn b 0 t x y

end TetrominoDeposition.Cell
