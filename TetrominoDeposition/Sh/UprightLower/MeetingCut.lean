/-
Le Chen. I6. Adapted from Sh/Lower/MeetingCut. Book, Chapter 20. Use I1 at the midpoint.
-/
module

public import TetrominoDeposition.Sh.UprightLowerTarget
public import TetrominoDeposition.Sh.UprightGrowth.MoveHinge
public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Selection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell Growth

/-- The flat score from the chosen parent path on (r,t] includes the
full continuation at the selected ancestor, with any launch at r. -/
lemma chosen_leg {n : Counts} (hn : good n) {r t : Time} (hr : r ≤ t) (y : ℤ) :
    ∃ (cs : List ℤ) (v : ℝ),
      moves (3/4) n full r y (Ioc r t) cs (barAncestor 0 r t n y) v ∧
      xi (3/4) n r 0 (barAncestor 0 r t n y) + v =
        score (3/4) n full y (Cell.initialWindow t) .output 0 := by
  let p := selected n (barParents 0 t n) (Ioc r t) y
  have hp : Route n (marks full) r y (Ioc r t) p.1 p.2.1 p.2.2 :=
    selected_route hn (Meeting.legal 0 t n) bddAbove_Ioc
      (fun _ h => ⟨h.1, fun _ h' => ⟨h'.1,h'.2.le.trans h.2⟩⟩) y
  refine ⟨p.1,reward (3/4) p.1,⟨⟨_,hp⟩,rfl⟩,?_⟩
  refine (Meeting.closed_value hn 0 hr y).symm.trans ?_
  simpa only [xi,zero_mul,add_zero] using Growth.run_score hn t 0 y

/-- Only the two prefixes need be selected. At the shared site, use
a single optimizing word below the cut, including the case of ties. -/
lemma Meet_of_ancestor {Ω : Type*} {N : Ω → Counts} {ω : Ω}
    (hn : good (N ω)) (t : Time) (n : ℕ)
    (he : barAncestor 0 (t/2) t (N ω) 0 = barAncestor 0 (t/2) t (N ω) n) :
    Meet N t n ω := by
  have hr : t/2 ≤ t := NNReal.half_le_self t
  obtain ⟨left,l,hl,hL⟩ := chosen_leg hn hr 0
  obtain ⟨right,b,hb,hB⟩ := chosen_leg hn hr n
  rw [← he] at hb hB
  let z := barAncestor 0 (t/2) t (N ω) 0
  obtain ⟨x,v,past,hp,hv⟩ := (run_max (ρ := 3/4) (s := 0) (t := t/2)
    (b := full) (y := z) hn (fun i => (0:ℝ) * i)).1
  have hv' : xi (3/4) (N ω) (t/2) 0 z = v := by
    simpa only [xi,zero_mul,zero_add] using hv
  refine ⟨z,x,past,left,right,v,l,b,hp,hl,hb,?_,?_⟩
  · rw [← hv']
    exact hL
  · rw [← hv']
    exact hB

end TetrominoDeposition.Sh.Upright.Ties
