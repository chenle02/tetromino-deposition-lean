/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.RetainedJump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

lemma eligible_near (u : ℝ) (r t : Time) (p : ParentHistory) (i : ℤ)
    (a b : Bool) (ha : eligible u r t p i a b = true) :
    ∃ j : ℤ, |j-i| ≤ 1 ∧ openOrigin u r t p j = 0 := by
  let c := proposedOffset u t p i a b
  have he : c ∈ readers (cell a) := best_legal a true b _
  rw [(cell_data a).2.1] at he
  exact ⟨i+c,by rw [abs_le]; split at he <;> simp at he <;> omega,of_decide_eq_true ha⟩

lemma tested_ancestor (hp : good p.1.1) (u : ℝ) (hrt : r < t)
    (hr : ring (portion true p.1.1 K) i t) :
    testCandidate u r t p K i = true ↔ ancestor u r t (maskedHistory p K true) i = 0 := by
  obtain ⟨he,hb⟩ := masked_read (p:=p) hp hr
  rw [origin_launch (masked_good (p:=p) hp K true) u hrt hr]
  simp only [testCandidate,eligible,he,hb,decide_eq_true_eq]

lemma sameBefore.self (p : ParentHistory) (t : Time) : sameBefore p p t :=
  fun _ _ _ => ⟨Iff.rfl,fun _ => ⟨rfl,rfl⟩⟩

end TetrominoDeposition.Cell
