/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.CarryWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {w v : List Launch}

structure Waiting (d : Bool) (k : ℤ) (p : Race) (h : Profile ℝ) (x r s : ℝ) : Prop where
  cut : p.cut = k
  valid : Optimal p h x r
  win : paid (chooseBoard d p.original) h (k+lane d) = (chosenValue d x r : Value)
  gap : (s:Value) ≤ chooseBoard (!d) p.enlarged (k+1) + (h (k+lane d) : Value)

variable {d : Bool}

lemma Waiting.ordinary (ht : Waiting d k p (readRow (i,e) h) x r s)
    (hl : i ≠ k) (hr : i ≠ k+1) :
    Waiting d k (send p (some i,e)) h x r s := by
  have he : readRow (i,e) h (k+lane d) = h (k+lane d) := by
    apply ite_eq_right
    cases d <;> simp [lane] <;> omega
  refine ⟨?_,ht.valid.step,?_,?_⟩
  · change nextCut (score p.original) p.cut i e = k
    simp [nextCut,ht.cut,hl,hr]
  · apply le_antisymm ((ht.valid.step.chosen d).2 ⟨k+lane d,rfl⟩)
    have hh := ht.win
    rw [paid,he] at hh
    change _ ≤ paid (chooseBoard d (act p.original i e)) h (k+lane d)
    rw [paid,chosen_act,← hh]
    exact add_le_add (spread_floor _ _ _ _) le_rfl
  · have hg := ht.gap
    rw [he] at hg
    change _ ≤ chooseBoard (!d) (act p.enlarged (imageSite p.cut i) e) (k+1) + _
    rw [chosen_act]
    exact hg.trans (add_le_add (spread_floor _ _ _ _) le_rfl)

lemma Waiting.extra (ht : Waiting d k p h x r s) (e : Bool) :
    Waiting d k (send p (none,e)) h x r s := by
  refine ⟨ht.cut,ht.valid.extra e,ht.win,ht.gap.trans (add_le_add ?_ le_rfl)⟩
  change _ ≤ chooseBoard (!d) (act p.enlarged (p.cut+1) e) (k+1)
  rw [chosen_act]
  exact spread_floor _ _ _ _

lemma Waiting.idle (ht : Waiting d k p (suffixHeight u (w++v)) x r s)
    (he : ∀ z ∈ w, z.1 ≠ some k ∧ z.1 ≠ some (k+1)) :
    Waiting d k (w.foldl send p) (suffixHeight u v) x r s := by
  induction w generalizing p with
  | nil => exact ht
  | cons z w ih =>
    obtain ⟨hl,hr⟩ := he z List.mem_cons_self
    apply ih _ (fun a ha => he a (List.mem_cons_of_mem _ ha))
    rcases z with ⟨_|i,e⟩
    · exact Waiting.extra ht e
    · exact Waiting.ordinary ht (fun e => hl (congrArg some e)) (fun e => hr (congrArg some e))

end Competition

end TetrominoDeposition.Cell
