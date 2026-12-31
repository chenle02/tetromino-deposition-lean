/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MasksAgree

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
  {K M : Bits}

lemma coupled_clocks (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) :
    ExtendsLine u r T (maskedHistory p (keepMask x) true)
      (accelerated δ u r T p J x) := by
  let K := keepMask x
  let M := changedMask δ u r T p J x
  refine ⟨masked_good hp _ _,masked_good hp _ _,mask_start h hp δ u x,?_,?_⟩
  · intro i t _ ho
    obtain ⟨hr,hk⟩ := (stream_ring (candidates_good hp).1 K true).mp ho
    have ha : ring (portion true p.1.1 M) i t :=
      (stream_ring (candidates_good hp).1 M true).mpr
        ⟨hr,(keep_changes h hp δ u x _).2.1 hk⟩
    obtain ⟨hb,hc⟩ := masked_read (p:=p) hp ho
    obtain ⟨hd,he⟩ := masked_read (p:=p) hp ha
    exact ⟨ha,hb.trans hd.symm,hc.trans he.symm⟩
  · intro i t ht ha ho
    obtain ⟨hr,hm⟩ := (stream_ring (candidates_good hp).1 M true).mp ha
    let z := slotAt (candidates p.1.1) i t
    have hk : K z = false := Bool.eq_false_iff.mpr fun hk =>
      ho ((stream_ring (candidates_good hp).1 K true).mpr ⟨hr,hk⟩)
    have he := (extra_eligible (x:=x) (δ:=δ) (u:=u) h hp hk hm).2
    have ht' : stamp (candidates p.1.1) T z = t :=
      (arrival_of_ring (candidates_good hp).1 hr ht.2).2
    rw [slotEligible,ht'] at he
    exact (tested_ancestor (p:=p) (K:=M) hp u ht.1 ha).mp he

end TetrominoDeposition.Cell
