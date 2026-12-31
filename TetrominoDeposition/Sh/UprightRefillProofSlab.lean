/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Translate ages to the positive slab. The last
ordinary face can be changed at time zero. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofTranslate
public import TetrominoDeposition.Exchange.OptionsFaces

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Slab

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Shells.Count (whole)
open Films (Sees)
open Exchange.Moments (time_move)
variable {X : AxisZ} {m : Counts} {H : Time} {d : Data} {p q : History} {J : Bool} {c : Layer}

lemma past (n : Counts) : Anchor.axis n = pastAxis n full := by
  refine Prod.ext ?_ rfl
  funext z u
  simp [Anchor.axis,pastAxis,Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,
    Cell.hits]

lemma shifted (h : Sees H 0 m X) : Shifted m full H X := by
  intro t ht i e
  simpa only [past,add_zero] using h t ht i e

lemma whole_iff : path m (pre H) (pre 0) p ↔ Whole m full H p := by
  simp only [Anchor.path,past,pre,NNReal.coe_zero,neg_zero,Whole]

lemma forward (h : Sees H 0 m X) (hp : path m (pre H) (pre 0) p) :
    whole H X (toSlab H p) := by
  rw [whole_slab]
  exact toSlab_mem (shifted h) (whole_iff.mp hp)

lemma backward (h : Sees H 0 m X) (hq : whole H X q) :
    ∃ p, path m (pre H) (pre 0) p ∧ q = toSlab H p := by
  rw [whole_slab] at hq
  obtain ⟨p,hp,rfl⟩ := of_slab (shifted h) hq
  exact ⟨p,whole_iff.mpr hp,rfl⟩

lemma to_pay : pay (toSlab H p) = pay p := by
  have e : Bar.actionReward ∘ moveStep H = Bar.actionReward := rfl
  simp only [pay,Bar.historyReward,toSlab,movePath,endAt,List.map_map,e]

lemma to_subcost {a b : Layer} {v : ℝ} :
    cost v ((toSlab H p).restrict (moveLayer H a) (moveLayer H b)) =
      cost v (p.restrict a b) := by
  rw [toSlab,movePath_restrict]
  have hr : (endAt (after 0) p).restrict a b = p.restrict a b := rfl
  rw [hr]
  have e : Bar.actionReward ∘ moveStep H = Bar.actionReward := rfl
  have h : ∀ u, (movePath H u).duration = u.duration := by
    intro u
    change time (moveLayer H u.last) - time (moveLayer H u.first) = _
    rw [time_move,time_move,History.duration]
    ring
  rw [cost,h,cost]
  simp only [pay,Bar.historyReward,movePath,List.map_map,e]

lemma on_past (hp : path m (pre H) (pre 0) p) (hc : (toSlab H p).On none c)
    (ht : time c < H) : p.On none (moveLayer (-(H:ℝ)) c) := by
  refine ⟨moveLayer_isLayer hc.1,?_,?_⟩
  · rw [← moveLayer_le (s := (H:ℝ)),moveLayer_neg']
    exact hc.2.1
  · rw [hp.2.2]
    apply le_of_lt
    apply Box.lt_time
    rw [time_move]
    change _ < -(↑(0:Time):ℝ)
    rw [NNReal.coe_zero]
    linarith

lemma at_site : (toSlab H p).site c = p.site (moveLayer (-(H:ℝ)) c) := by
  have h := toSlab_site (p := p) (hor := H) (moveLayer (-(H:ℝ)) c)
  rwa [moveLayer_neg'] at h

end TetrominoDeposition.Sh.Upright.Refill.Slab
