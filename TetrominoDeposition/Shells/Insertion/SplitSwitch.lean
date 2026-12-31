/-
Le Chen. S6 insertion. Which launches are taken from the second axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitCuts
public import TetrominoDeposition.Shells.Insertion.SplitExterior
public import TetrominoDeposition.Shells.Selected.TracePass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

open Selected (SafePair safe_chain patchChain patchFlip)

def swapped (b : Band) (o : Origin) (w : AxisZ × AxisZ) : AxisZ :=
  ((patchChain (cuts b o true) (w.1.1,w.2.1)).1,
   (patchChain (cuts b o false) (w.1.2,w.2.2)).1)

lemma side_swapped (b : Band) (o : Origin) (X Y : AxisZ) (e : Bool) :
    side (swapped b o (X,Y)) e =
      (patchChain (cuts b o e) (side X e,side Y e)).1 := by
  cases e <;> rfl

def Silent (b : Band) (o : Origin) (X : AxisZ) : Prop :=
  ∀ t, t = o.1 ∨ t = o.1+b.span → ∀ z, ¬ Launch X t z

lemma swapped_exchange {b : Band} {o : Origin} {X Y : AxisZ} (hb : 0 < b.span)
    (h : ∀ e, SafePair (side X e) (side Y e)) (hx : Silent b o X) (hy : Silent b o Y) :
    RegularAxis (swapped b o (X,Y)) ∧ Exchange b o X Y (swapped b o (X,Y)) := by
  classical
  have hh (e : Bool) := safe_chain (h e) (cuts b o e)
  refine ⟨((hh true).1.1).axis (hh false).1.1,?_⟩
  intro t z
  by_cases ht : t = 0
  · subst t
    exact ⟨fun _ => iff_of_false (Selected.zero_quiet _ _) (Selected.zero_quiet _ _),
      fun _ => iff_of_false (Selected.zero_quiet _ _) (Selected.zero_quiet _ _)⟩
  obtain ⟨e,he⟩ : ∃ e, 0 < dir e t := by
    rcases lt_or_gt_of_ne ht with h'|h'
    · exact ⟨false,neg_pos.mpr h'⟩
    · exact ⟨true,h'⟩
  have hs : Launch (swapped b o (X,Y)) t z ↔
      if patchFlip (dir e t).toNNReal z.1 (cuts b o e) then
        Launch Y t z else Launch X t z := by
    rw [launch_side he,side_swapped,(hh e).2.1,launch_side he,launch_side he]
  by_cases hf : t = o.1 ∨ t = o.1+b.span
  · have hz : ¬ Launch (swapped b o (X,Y)) t z := by
      rw [hs]
      split
      · exact hy t hf z
      · exact hx t hf z
    exact ⟨fun _ => iff_of_false hz (hy t hf z),fun _ => iff_of_false hz (hx t hf z)⟩
  have hp := flip_iff hb he (not_or.mp hf).1 (not_or.mp hf).2 z.1
  constructor
  · intro ha
    rw [hs,ite_eq_left (hp.mpr ha)]
  · intro ha
    rw [hs,ite_eq_right (mt hp.mp ha)]

end Split

end TetrominoDeposition.Shells.Insertion
