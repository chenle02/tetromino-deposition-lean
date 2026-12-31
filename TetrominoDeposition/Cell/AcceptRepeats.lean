/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.ExtraMark

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {A : ParentHistory} {s a b : Time} {e d : Bool} {c : ℤ}

variable {Λ : Finset ℤ} {x : TrialField} {δ : unitInterval} {J F G : List Slot}
  {K M X : Bits}

/-- A successful eligible proposal in the box appears in the changed
history with its own launch type. Assume the density never stops. -/
structure AcceptsRepeats (u : ℝ) (r T : Time) (Λ : Finset ℤ)
    (O A D : ParentHistory) (X : Bits) : Prop extends ExtendsLine u r T O A where
  discarded : good D.1.1
  separate : ∀ i t, ring O.1.1 i t → ¬ring D.1.1 i t
  accepts : ∀ i ∈ Λ, ∀ t ∈ Ioc r T, ring D.1.1 i t →
    let z := slotAt D.1.1 i t
    X z = true → eligible u r t O i (D.1.2 z) (D.2 z) = true →
    ring A.1.1 i t ∧ A.1.2 (slotAt A.1.1 i t) = D.1.2 z

lemma chronology.contains (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hi : i ∈ Λ) (ht : t ∈ Ioc r T) (hr : ring (candidates p.1.1) i t) :
    slotAt (candidates p.1.1) i t ∈ J :=
  (h.1 _).mpr ⟨hi,(((candidates_good hp).1 i).2.1.le_leftLim ht.1),
    (arrival_of_ring (candidates_good hp).1 hr ht.2).1⟩

lemma accept_repeats (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hs : boxStop δ u r T p J x = 0) :
    AcceptsRepeats u r T Λ (maskedHistory p (keepMask x) true)
      (accelerated δ u r T p J x) (maskedHistory p (keepMask x) false)
      (compress (keepMask x) false (extraMask x)) := by
  let K := keepMask x
  let M := changedMask δ u r T p J x
  have hg := (candidates_good hp).1
  have he := coupled_clocks h hp δ u x
  refine ⟨he,masked_good (p:=p) hp K false,?_,?_⟩
  · intro j a ho hd
    have h₁ := (stream_ring hg K true).mp ho
    have h₂ := (stream_ring hg K false).mp hd
    exact (show true ≠ false by decide) (h₁.2.symm.trans h₂.2)
  intro j hj a ha hd z hx ht
  have hr := ((stream_ring hg K false).mp hd).1
  let q := slotAt (candidates p.1.1) j a
  have hm (B : Bits) : compress K false B z = B q := streamMarks.2.1 _ hp K false B j a hd
  have ha' : stamp (candidates p.1.1) T q = a := (arrival_of_ring hg hr ha.2).2
  have ha'' : eligible u r a (maskedHistory p K true) j (p.1.2 q) (p.2 q) = true := by
    rw [← hm p.1.2,← hm p.2]
    exact ht
  have hc : slotEligible u r T p M q = true := by
    rw [slotEligible,ha']
    exact he.preserve_test ha ha''
  have hb := (keep_changes h hp δ u x q).2.2 hs (h.contains hp hj ha hr)
    ((hm (extraMask x)).symm.trans hx) hc
  have hq : ring (portion true p.1.1 M) j a := (stream_ring hg M true).mpr ⟨hr,hb⟩
  exact ⟨hq,(masked_read (p:=p) hp hq).1.trans (hm p.1.2).symm⟩

end TetrominoDeposition.Cell
