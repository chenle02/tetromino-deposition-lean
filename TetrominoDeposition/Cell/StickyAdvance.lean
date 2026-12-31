/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.FirstSticky

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma one_right (hn : good n) (hsr : s < r) (hrt : r ≤ t)
    (h : ring (stream true n b) y r) : canReach n b s t (y+1) y := by
  obtain ⟨hr,he⟩ := ((decomposition _ hn.1 b).2 true).2 y r |>.mp h
  have hf : fires n (marks b) y r (cell true) := ⟨hr,by simp only [marks,he]⟩
  obtain ⟨cs,q,ht,_⟩ := self_route (left_answer reads_raise hn (marks b) 0 hsr (y+1))
  refine canReach.join hn hsr.le hrt ?_ (stay_reaches hn b hrt _)
  exact canReach.of_route (.step ⟨hsr,le_rfl⟩ hf (by simp [(cell_data _).1])
    (fun _ hv _ => hv.2) (by simp [(cell_data _).2.1]) ht)

lemma hop_right (hn : good n) (h : stream true n b y r < stream true n b y t) :
    canReach n b r t (y+1) y := by
  have hs := ((decomposition _ hn.1 b).2 true).1
  exact one_right hn (before_arrival hs h le_rfl) (arrival_horizon _ _ _ _)
    (arrival_spec hs h).1

lemma right_iff_move (hn : good n) (hst : s ≤ t) (hy : y < x) :
    canReach n b s t x y ↔ ∃ q : TrialCut s t, canReach n b s (trialTime q) x (y+1) ∧
      stream true n b y (trialTime q) < stream true n b y t := by
  constructor
  · intro h
    obtain ⟨a,_,cs,hr⟩ := optimal_weight hn hst h
    exact first_sticky hn hr Subset.rfl hy
  · rintro ⟨q,hq,h⟩
    exact canReach.join hn q.property.1.le q.property.2.le hq (hop_right hn h)

end TetrominoDeposition.Cell
