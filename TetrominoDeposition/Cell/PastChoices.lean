/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.PastValues

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

def retainedParents (u : ℝ) (T : Time) (p : ParentHistory) :=
  bestParents p.1.1 p.1.2 0 T (initialLine u) true p.2

lemma retained_legal (u : ℝ) (T : Time) (p : ParentHistory) :
    Legal p.1.2 (retainedParents u T p) :=
  parents_legal _ _ _ _ _ _ _

lemma retained_rule (hp : good p.1.1) (hr : ring p.1.1 i t) (ht : t ≤ T) (u : ℝ) :
    let z := slotAt p.1.1 i t
    retainedParents u T p z = proposedOffset u t p i (p.1.2 z) (p.2 z) :=
  current_choice hp.1 hr ht (b:=p.1.2) (h:=initialLine u) (s:=0) (stay:=true) (R:=p.2)

lemma sameBefore.parent (h : sameBefore p q t) (hp : good p.1.1) (hq : good q.1.1)
    (hr : ring p.1.1 i v) (hv : v < t) (ht : t ≤ T) (hs : t ≤ s) (u : ℝ) :
    retainedParents u T p (slotAt p.1.1 i v) = retainedParents u s q (slotAt q.1.1 i v) := by
  obtain ⟨he,hd⟩ := h i v hv
  rw [retained_rule hp hr (hv.le.trans ht),retained_rule hq (he.mp hr) (hv.le.trans hs),
    (hd hr).1,(hd hr).2]
  exact h.offset hp hq hv.le hr.1 u _ _ _

lemma sameBefore.follow (h : sameBefore p q t) (hp : good p.1.1) (hq : good q.1.1)
    (hw : w ⊆ Iio t) (ht : t ≤ T) (hs : t ≤ s)
    (hf : follows p.1.1 (retainedParents u T p) w i l) :
    follows q.1.1 (retainedParents u s q) w i l := by
  induction l generalizing i w with
  | nil => exact fun v hv r => hf v hv ((h i v (hw hv)).1.mpr r)
  | cons c l ih =>
    obtain ⟨v,hv,hr,hl,hc,hf'⟩ := hf
    exact ⟨v,hv,(h i v (hw hv)).1.mp hr,
      fun j hj r => hl j hj ((h i j (hw hj)).1.mpr r),
      hc.trans (h.parent hp hq hr (hw hv) ht hs u),ih (fun _ hz => hw hz.1) hf'⟩

end TetrominoDeposition.Cell
