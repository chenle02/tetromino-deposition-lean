/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.EligibilityTarget
public import TetrominoDeposition.Cell.ProposalClosure
public import TetrominoDeposition.Cell.DescendantClosure
public import TetrominoDeposition.Graphical.Space

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

/-- Before time t the actual launches have the same marks, even if
the two arrays have been indexed differently. -/
def sameBefore (p q : ParentHistory) (t : Time) : Prop :=
  ∀ i v, v < t →
    (ring p.1.1 i v ↔ ring q.1.1 i v) ∧
    (ring p.1.1 i v →
      p.1.2 (slotAt p.1.1 i v) = q.1.2 (slotAt q.1.1 i v) ∧
      p.2 (slotAt p.1.1 i v) = q.2 (slotAt q.1.1 i v))

lemma masked_good (hp : good p.1.1) (K : Bits) (e : Bool) :
    good (maskedHistory p K e).1.1 := portion_good hp e K

lemma masked_read (hp : good p.1.1) (hr : ring (portion true p.1.1 K) i v) :
    let z := slotAt (candidates p.1.1) i v
    let q := maskedHistory p K true
    q.1.2 (slotAt q.1.1 i v) = p.1.2 z ∧ q.2 (slotAt q.1.1 i v) = p.2 z := by
  have h := streamMarks.2.1 _ hp K true
  exact ⟨h p.1.2 i v hr,h p.2 i v hr⟩

lemma mask_before (hp : good p.1.1) (h : earlierMask p.1.1 t K L) :
    sameBefore (maskedHistory p K true) (maskedHistory p L true) t := by
  intro i v hv
  have he : ring (portion true p.1.1 K) i v ↔ ring (portion true p.1.1 L) i v := by
    rw [portion,portion,stream_ring (candidates_good hp).1,stream_ring (candidates_good hp).1]
    exact and_congr_right fun hx => by rw [show K (i,_) = L (i,_) from h i v hv hx]
  refine ⟨he,fun hr => ?_⟩
  obtain ⟨ha,hb⟩ := masked_read (p:=p) hp hr
  obtain ⟨hc,hd⟩ := masked_read (p:=p) hp (he.mp hr)
  exact ⟨ha.trans hc.symm,hb.trans hd.symm⟩

end TetrominoDeposition.Cell
