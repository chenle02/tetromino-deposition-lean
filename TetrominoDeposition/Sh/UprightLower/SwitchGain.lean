/- Le Chen. I6. Adapted from Sh/Lower/SwitchGain. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Room

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

variable {y a i : ℤ} {e : Bool} {q : ℕ} {U V : List Launch}

lemma box_gain_of_room (hd : MoveDuality) (hg : MoveGain) (hy : 1 ≤ y)
    (hi : i ∈ Finset.Icc (-q : ℤ) q)
    (ht : turned y a (keepOrdinary U) (i,e) (keepOrdinary V))
    (ha : flatTie y a (keepOrdinary U ++ (i,e) :: keepOrdinary V))
    (hr : room (contest y (price a) (keepOrdinary U ++ [(i,e)])).cut V) :
    3/4 ≤ MoveSearch.gain (3/4) (-q : ℤ) (2*q+2) y 0 (price a) (U ++ (some i,e)::V) := by
  obtain ⟨rfl,j,hb,hj⟩ := switch_info hd hg hy ht ha
  let x := read (keepOrdinary U ++ (i,true)::keepOrdinary V) 0
  let s := x - read (keepOrdinary V) j
  let p := state (-q : ℤ) (2*q+2) y (price a) U
  have ho := state_dom hg hy (price a) (-q : ℤ) (2*q+2) U
  obtain ⟨h₀,h₁⟩ := state_eq (-q : ℤ) (2*q+2) y (price a) U
  have hB : Boundary p.original p.cut i j s := by
    unfold p
    rw [h₀,h₁]
    exact hb
  have hc := hb.cut (contest_order hg hy (price a) (keepOrdinary U))
  have he : (contest y (price a) (keepOrdinary U ++ [(i,true)])).cut = j := by
    rw [contest_last]
    exact hc
  rw [he] at hr
  have hv : Held (state (-q : ℤ) (2*q+2) y (price a) (U ++ [(some i,true)])) j s := by
    rw [push_letter]
    refine ⟨hB.cut ho.1,?_,vacancy hB ho⟩
    change (s:Value) ≤ (MoveSearch.act (3/4) (state (-q : ℤ) (2*q+2) y (price a) U).original i true).left j
    rw [h₀]
    exact (old_score hj.1).ge
  have hj' : i-1 ≤ j ∧ j ≤ i+1 := by
    rcases hb with ⟨h,h',_⟩ | ⟨h,h',_⟩ <;> omega
  have hi' := Finset.mem_Icc.mp hi
  have ew : (U ++ [(some i,true)]) ++ V = U ++ (some i,true)::V := by simp
  have ek : keepOrdinary ((U ++ [(some i,true)]) ++ V) =
      keepOrdinary U ++ (i,true)::keepOrdinary V := by
    simp only [ew,keepOrdinary,List.filterMap_append,List.filterMap_cons,Option.map_some]
  rw [← ew]
  refine room_gain hd hg hy (by omega) (by omega) hv hr ?_ (by rwa [ek])
  rw [ek]
  exact sub_add_cancel _ _

end TetrominoDeposition.Sh.Upright.Ties
