/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostPrice
public import TetrominoDeposition.Cell.StripCostSum

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

open StripCost

/-- Cost on the common event from the flagged fourth moment and the two counts. -/
theorem stripCost : StripCost.{v} := by
  intro Ω _ P _ p n K A S C π ha hs hc hp U F E D B H e V hu h hv hh
  let f := fun a i ω => ∑ k ∈ shifts K, V a i k ω
  let x := fun a i => ∑ k ∈ shifts K, P.real (U ∩ F a ∩ E a i k)
  let y := fun a i => P.real (H a i)
  have hi (a i) : Integrable (f a i) P := by
    refine integrable_finsetSum _ fun k hk => ?_
    obtain ⟨he,hd⟩ := ((h a).2 i).1 k hk
    exact cost_integrable he (h a).1 hd
  have hw (a i) : A^16*B^3 * (∫ ω in U, f a i ω ∂P) ≤
      B^4 * x a i + A^64*B^4*y a i + 96*C*π*B^4 := by
    obtain ⟨hd,hm,he,hb⟩ := (h a).2 i
    exact (integrate ha hs hu (h a).1 hd hm he).trans (add_le_add le_rfl hb)
  have hv' : (∑ a, ∑ i, x a i) ≤ C^2*π*A*((p:ℝ)*n) := hv.trans_eq (by ring)
  have hh' : (∑ a, ∑ i, y a i) ≤ (C^2+2*C)*π*((p:ℝ)*n)*A^(-(65:ℝ)) :=
    hh.trans_eq (by ring)
  have hr : 0 ≤ (p:ℝ)*n := by positivity
  have ht := (aggregate hi hw).trans (price ha hs hc hp hr hv' hh')
  exact (unscale ha hs hc hp hr ht).trans_eq (by ring)

end TetrominoDeposition.Cell
