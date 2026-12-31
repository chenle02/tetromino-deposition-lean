/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.PastChoices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

lemma sameBefore.word (h : sameBefore p q t) (hp : good p.1.1) (hq : good q.1.1)
    (hw : w ⊆ Iio t) (ht : t ≤ T) (hs : t ≤ s) (u : ℝ) (i : ℤ) :
    (selected p.1.1 (retainedParents u T p) w i).1 =
      (selected q.1.1 (retainedParents u s q) w i).1 :=
  (follows_selected (h.follow hp hq hw ht hs (selected_spec hp (retained_legal u T p)
    ⟨t,fun _ hv => le_of_lt (hw hv)⟩ i))).symm

lemma sameBefore.origin (h : sameBefore p q t) (hp : good p.1.1) (hq : good q.1.1)
    (u : ℝ) (r : Time) (i : ℤ) : openOrigin u r t p i = openOrigin u r t q i :=
  congrArg (fun l : List ℤ => i + l.sum)
    (h.word hp hq (w:=Ioo r t) (fun _ hv => hv.2) le_rfl le_rfl u i)

lemma pretest_mask (hp : good p.1.1) (h : earlierMask p.1.1 t K L) (ht : 0 < t)
    (u : ℝ) (r : Time) (i : ℤ) :
    testCandidate u r t p K i = testCandidate u r t p L i := by
  have he := mask_before hp h
  have hk := masked_good (p:=p) hp K true
  have hl := masked_good (p:=p) hp L true
  simp only [testCandidate,eligible,he.offset hk hl le_rfl ht,he.origin hk hl]

end TetrominoDeposition.Cell
