/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.ExtraTrials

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

lemma early_equal (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField)
    (ht : t ≤ r) (hr : ring (candidates p.1.1) i t) :
    let z := slotAt (candidates p.1.1) i t
    changedMask δ u r T p J x z = keepMask x z := by
  intro z
  refine outside_changed _ _ _ _ _ _ ?_
  intro hz
  have hT := (h.time hp hz).1
  have he : stamp (candidates p.1.1) T z = t :=
    (arrival_of_ring (candidates_good hp).1 hr (ht.trans (hT.1.le.trans hT.2))).2
  exact hT.1.not_ge (he.trans_le ht)

lemma mask_start (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) (i : ℤ) :
    lineValue u (maskedHistory p (keepMask x) true) r i =
      lineValue u (accelerated δ u r T p J x) r i := by
  let M := changedMask δ u r T p J x
  have ho := masked_good (p:=p) hp (keepMask x) true
  have ha := masked_good (p:=p) hp M true
  obtain ⟨k,hk⟩ := ho.2 0 r bot_le i
  refine local_flow reads_real ho _ 0 r bot_le i (k+1) hk _ _ _ _ ha (fun _ _ => rfl)
    ?_ r ⟨bot_le,le_rfl⟩
  intro j _ v hv g
  have he : ring (portion true p.1.1 (keepMask x)) j v ↔ ring (portion true p.1.1 M) j v := by
    rw [portion,portion,stream_ring (candidates_good hp).1,stream_ring (candidates_good hp).1]
    exact and_congr_right fun hr => by
      rw [show M (j,_) = keepMask x (j,_) from early_equal h hp δ u x hv.2 hr]
  constructor
  · rintro ⟨hr,hg⟩
    have eq := (masked_read (p:=p) hp (he.mp hr)).1.trans
      (masked_read (p:=p) hp hr).1.symm
    exact ⟨he.mp hr,(congrArg cell eq).trans hg⟩
  · rintro ⟨hr,hg⟩
    have eq := (masked_read (p:=p) hp (he.mpr hr)).1.trans
      (masked_read (p:=p) hp hr).1.symm
    exact ⟨he.mpr hr,(congrArg cell eq).trans hg⟩

end TetrominoDeposition.Cell
