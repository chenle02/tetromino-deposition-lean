/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.FinishedCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

def longSticky (N : Ω → Counts) (B : Ω → Bits) (s t : Time) (y : ℤ) (k : ℕ) :=
  {ω | ∃ p ∈ stickyPaths (N ω) (B ω) s t y, k ≤ p.1.length}

lemma longSticky_meas (h : MarkedClocks α P N B) (s t : Time) (y : ℤ) (k : ℕ) :
    NullMeasurableSet (longSticky N B s t y k) P := by
  let A := ⋃ j : ℕ, ⋃ _ : k ≤ j, ⋃ l ∈ moveWords j, finished N B s t y j l
  have hm : MeasurableSet A := MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => MeasurableSet.biUnion (moveWords j).countable_toSet
      (fun _ _ => finished_meas h _ _ _ _ _)
  refine hm.nullMeasurableSet.congr ?_
  filter_upwards [regular_ae h.1] with ω hw
  simp only [A,mem_iUnion]
  constructor
  · rintro ⟨j,hj,l,hl,hf⟩
    exact ⟨wordValue y l,(word_in_sticky hw (B ω) hl y s t).mpr hf,
      hj.trans_eq (word_length hl).symm⟩
  · rintro ⟨p,hp,hk⟩
    have hc : p.1 ∈ moveWords p.1.length := route_word hp
    have he : p = wordValue y p.1 := route_value hp
    exact ⟨_,hk,p.1,hc,(word_in_sticky hw (B ω) hc y s t).mp (he ▸ hp)⟩

lemma word_take (h : cs ∈ moveWords cs.length) (hk : k ≤ cs.length) :
    cs.take k ∈ moveWords k := by
  induction k generalizing cs with
  | zero => simp [moveWords]
  | succ k ih =>
    cases cs with
    | nil => simp at hk
    | cons c cs =>
      obtain ⟨hc,hs⟩ := moveWords_cons.mp h
      exact moveWords_cons.mpr ⟨hc,ih hs (Nat.le_of_succ_le_succ hk)⟩

end TetrominoDeposition.Cell
