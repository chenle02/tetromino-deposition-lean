/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.FirstWinner

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {side : EndFixed} {w : Window}
  {z x y i q : ℤ} {u v : ℝ} {p : ℤ × ℤ}

def firstTest (S : Set (ℤ × ℤ)) (side : EndFixed) (u : ℝ) (p : ℤ × ℤ) :=
  p ∈ S ∧ ∀ q ∈ S, pay side u q ≤ pay side u p ∧ (pay side u q = pay side u p → p.1 ≤ q.1)

def chooseScore (S : Set (ℤ × ℤ)) (side : EndFixed) (u : ℝ) :=
  pick (firstTest S side u) (fun p => (pay side u p,p.1)) (0,0)

lemma unique_first {S : Set (ℤ × ℤ)} (hp : firstTest S side u p) :
    uniqueAt (firstTest S side u) p := by
  refine ⟨hp,?_⟩
  rintro ⟨i,q⟩ hq
  have h := hp.2 _ hq.1
  have g := hq.2 _ hp.1
  have he := le_antisymm h.1 g.1
  have hi : i = p.1 := le_antisymm (g.2 he.symm) (h.2 he)
  subst i
  refine Prod.ext rfl ?_
  simp only [pay,add_left_inj,Int.cast_inj] at he
  exact he

lemma choose_eq (hn : good n) (hd : exactDepth n) :
    chooseScore (choices n b z w side) side u = scores n b z w side u := by
  have hm := score_is_max (b := b) (w := w) (z := z) (side := side) (u := u) hn hd
  have hf := least_winner (b := b) (w := w) (z := z) (side := side) (u := u) hn hd
  let i := (scores n b z w side u).2
  obtain ⟨q,hq,he⟩ := hf.1
  have test : firstTest (choices n b z w side) side u (i,q) := by
    refine ⟨hq,?_⟩
    rintro ⟨j,a⟩ ha
    exact ⟨(hm.2 (mem_image_of_mem _ ha)).trans he.ge,
      fun eq => hf.2 ⟨a,ha,eq.trans he⟩⟩
  rw [chooseScore,pick_eq _ _ (unique_first test)]
  exact Prod.ext he rfl

end TetrominoDeposition.Cell
