/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.ElapsedRings

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {a s t : Time} {n : Counts} {b : Marks} {i x y q : ℤ}
  {g : Mark} {w : Set Time} {cs : List ℤ}

def moved (a : Time) (w W : Set Time) : Prop :=
  (∀ u ∈ w, 0 < u ∧ a+u ∈ W) ∧ ∀ v ∈ W, ∃ u ∈ w, a+u = v

lemma moved_open (a s t : Time) : moved a (Ioo s t) (Ioo (a+s) (a+t)) := by
  refine ⟨fun u hu => ⟨lt_of_le_of_lt bot_le hu.1,add_lt_add_right hu.1 a,
    add_lt_add_right hu.2 a⟩,?_⟩
  intro v hv
  have e := add_tsub_cancel_of_le (le_self_add.trans hv.1.le : a ≤ v)
  refine ⟨v-a,⟨(add_lt_add_iff_left a).mp ?_,(add_lt_add_iff_left a).mp ?_⟩,e⟩
  · rw [e]; exact hv.1
  · rw [e]; exact hv.2

lemma moved_closed (a s t : Time) : moved a (Ioc s t) (Ioc (a+s) (a+t)) := by
  refine ⟨fun u hu => ⟨lt_of_le_of_lt bot_le hu.1,add_lt_add_right hu.1 a,
    add_le_add_right hu.2 a⟩,?_⟩
  intro v hv
  have e := add_tsub_cancel_of_le (le_self_add.trans hv.1.le : a ≤ v)
  refine ⟨v-a,⟨(add_lt_add_iff_left a).mp ?_,(add_le_add_iff_left a).mp ?_⟩,e⟩
  · rw [e]; exact hv.1
  · rw [e]; exact hv.2

lemma elapsed_chain (h : regular n) {k : ℕ} {W : Set Time} (hw : moved a w W)
    (hc : chain (elapsed a n) s k x w) : chain n (a+s) k x W := by
  induction k generalizing x w W with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,tail⟩ := hc
    obtain ⟨hp,hm⟩ := hw.1 u hu
    exact ⟨a+u,hm,j,hj,(elapsed_ring h hp).mp hr,c,hc,ih (moved_open _ _ _) tail⟩

lemma elapsed_good (h : good n) (a : Time) : good (elapsed a n) := by
  refine ⟨elapsed_regular h.1 a,?_⟩
  intro s t hst x
  obtain ⟨k,hk⟩ := h.2 _ _ (add_le_add_right hst a) x
  exact ⟨k,fun hc => hk (elapsed_chain h.1 (moved_closed a s t) hc)⟩

end TetrominoDeposition.Cell
