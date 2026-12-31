/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.Elapsed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {a s t : Time} {n : Counts} {b : Marks} {i x y q : ℤ}
  {g : Mark} {w : Set Time} {cs : List ℤ}

lemma elapsed_value (h : regular n) (t a : Time) (i : ℤ) :
    n i a + elapsed a n i t = n i (a+t) :=
  Nat.add_sub_of_le ((h i).2.1 le_self_add)

lemma elapsed_ring (h : regular n) (ht : 0 < t) :
    ring (elapsed a n) i t ↔ ring n i (a+t) := by
  have hx := elapsed_left h ht a i
  have hy := elapsed_value h t a i
  have ha : 0 < a+t := lt_of_le_of_lt bot_le (lt_add_of_pos_right a ht)
  unfold ring
  rw [and_iff_right ht,and_iff_right ha,← hx,← hy,add_lt_add_iff_left]

lemma elapsed_regular (h : regular n) (a : Time) : regular (elapsed a n) := by
  intro i
  refine ⟨by simp [elapsed],elapsed_mono h a i,elapsed_cadlag h a i,?_,?_⟩
  · intro T
    have inj : Injective (fun r : Time => a+r) := fun _ _ => add_left_cancel
    apply (((h i).2.2.2.1 (a+T)).preimage inj.injOn).subset
    rintro t ⟨ht,hr⟩
    exact ⟨add_le_add_right ht a,(elapsed_ring h hr.1).mp hr⟩
  · intro t hr
    obtain ⟨eq,apart⟩ := (h i).2.2.2.2 _ ((elapsed_ring h hr.1).mp hr)
    constructor
    · have := elapsed_left h hr.1 a i
      have := elapsed_value h t a i
      omega
    · intro j hj
      have := apart j hj
      have := elapsed_left h hr.1 a j
      have := elapsed_value h t a j
      omega

lemma resume_fire (h : regular n) (ht : 0 < t) :
    fires (elapsed a n) (resumeAt a (n,b)).2 i t g ↔ fires n b i (a+t) g := by
  change ring (elapsed a n) i t ∧ b (i,n i a + leftLim (elapsed a n i) t) = g ↔ _
  rw [elapsed_ring h ht,elapsed_left h ht]
  rfl

lemma resume_cover (h : regular n) (ht : 0 < t) :
    cover (elapsed a n) (resumeAt a (n,b)).2 x t ↔ cover n b x (a+t) := by
  simp only [cover,resume_fire h ht]

end TetrominoDeposition.Cell
