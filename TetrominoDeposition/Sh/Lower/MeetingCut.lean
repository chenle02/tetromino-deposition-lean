/-
Le Chen. T:sh-order. A common cut ancestor gives a common optimal continuation for the
anchor scores. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorLowerTarget
public import TetrominoDeposition.Sh.AnchorMeeting.Selection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Lower

open Graphical

/-- The flat score from the chosen parent path on (r,t] includes the
full continuation at the selected ancestor, with any launch at r. -/
lemma chosen_leg {n : Counts} (hn : good n) {r t : Time} (hr : r ≤ t) (y : ℤ) :
    ∃ (cs : List ℤ) (v : ℝ),
      moves 1 n full r y (Ioc r t) cs (anchorAncestor 0 r t n y) v ∧
      xi 1 n r 0 (anchorAncestor 0 r t n y) + v =
        score 1 n full y (Cell.initialWindow t) .output 0 := by
  have h := anchorParentSelection n hn 0 t
  have hm := (h.2.1 r t hr le_rfl (Ioc r t) Ioo_subset_Ioc_self Subset.rfl y).1
  refine ⟨_,_,hm,?_⟩
  have hs : xi 1 n t 0 y = score 1 n full y (Cell.initialWindow t) .output 0 := by
    simpa only [xi,zero_mul,add_zero] using run_score hn t 0 y
  exact ((h.2.2 r hr).2 y).1.symm.trans hs

/-- Only the two prefixes need be selected. At the shared site, use
a single optimizing word below the cut, including the case of ties. -/
lemma anchorMeet_of_ancestor {Ω : Type*} {N : Ω → Counts} {ω : Ω}
    (hn : good (N ω)) (t : Time) (n : ℕ)
    (he : anchorAncestor 0 (t/2) t (N ω) 0 = anchorAncestor 0 (t/2) t (N ω) n) :
    anchorMeet N t n ω := by
  have hr : t/2 ≤ t := NNReal.half_le_self t
  obtain ⟨left,l,hl,hL⟩ := chosen_leg hn hr 0
  obtain ⟨right,b,hb,hB⟩ := chosen_leg hn hr n
  rw [← he] at hb hB
  let z := anchorAncestor 0 (t/2) t (N ω) 0
  obtain ⟨x,v,past,hp,hv⟩ := (run_max (ρ := 1) (s := 0) (t := t/2)
    (b := full) (y := z) hn (fun i => (0:ℝ) * i)).1
  have hv' : xi 1 (N ω) (t/2) 0 z = v := by
    simpa only [xi,zero_mul,zero_add] using hv
  refine ⟨z,x,past,left,right,v,l,b,hp,hl,hb,?_,?_⟩
  · rw [← hv']
    exact hL
  · rw [← hv']
    exact hB

end TetrominoDeposition.Sh.Lower
