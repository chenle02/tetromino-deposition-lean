/-
Le Chen. T:sh-order, W1–W3, the shell input. Book, Chapters 16 and 20 P:tt-shells.
-/
module

public import TetrominoDeposition.Sh.TwoCopy.Paths

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.TwoCopy

open Shells Shells.Variables
open AnchorShell (halfLaw half_prob marked)

universe u

/-- The bridge. The tests are chosen from the law of a half record, before the exponent, the width
and the size. -/
theorem fromCosts : FromCosts.{u} := by
  intro input g S hg hs M hM d e p hd hde _
  obtain ⟨hp,hN,hq,_⟩ := hM
  have := half_prob hN
  obtain ⟨B₀,hB,h⟩ := Square.lifted_costs.{u} input hg hs hN
  obtain ⟨J,hj,hJ⟩ := large_J hs B₀
  obtain ⟨ε,hε,hε',ht⟩ := small_eps hj
  obtain ⟨F,hF,hcost⟩ := h ε hε hε'
  obtain ⟨C,m,E,he⟩ := Square.supply hcost
  obtain ⟨ρ₀,hρ₀,run⟩ := Square.assigned_of_slab hs hF (input g S hg hs).1 he
    (fun X hx => (cuttingPlanarity X hx).1) hd hB hj hJ hε hε' ht p
  refine ⟨ρ₀,hρ₀,fun ρ hρ hρ' => ⟨reader S.B E,support S.B E,?_⟩⟩
  intro Q
  have hQ : Q = pairLaw (halfLaw M.μ Swap.counts) := (Square.values_law hq).map_eq
  obtain ⟨loc,tail,rare,freq⟩ :=
    BarSwap.reader_probability (marked hN) he.readings S.B hρ hd hde
  rw [hQ]
  exact ⟨loc,tail,rare,freq,fun D _ => Square.support_fresh hN hq he D,
    (run ρ hρ hρ').paths hd e⟩

end TetrominoDeposition.Sh.TwoCopy
