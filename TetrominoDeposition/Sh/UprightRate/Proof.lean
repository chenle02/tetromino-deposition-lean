/-
Le Chen. I5, Chapter 20. The bar rate with the fast return and both exclusions at the
same rate, from I1 and the segment bound.
-/
module

public import TetrominoDeposition.Sh.UprightRate.ReturnProof
public import TetrominoDeposition.Sh.UprightRate.UpperProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright

universe u

open Gain

/-- The rate of I1 satisfies both power bounds and allows the choice of gain. -/
theorem barRate_of_facts (h : UprightGrowth.{u}) (hs : BarSegment.{u}) {I : ℝ → ℝ}
    (hI : RateFacts.{u} I) : BarRate.{u} I := by
  obtain ⟨σ,C,hσ,hσ1,hC,hu⟩ := rateUpper h hs hI
  obtain ⟨hb,h0,hm,hx,c,hc,hl⟩ := hI
  have hp : Cell.Rate.PowerBounds I σ c C := fun b b0 b1 => ⟨hl b b0 b1,hu b b0 b1⟩
  exact ⟨hb,h0,hm,hx,⟨σ,c,C,hσ,hσ1,hc,hC,hp⟩,Cell.choiceFromBounds I σ c C hσ hc hC hp⟩

/-- **The third clause of the bar local tests**: one rate with its return and exclusions. -/
theorem barRateReturn (h : UprightGrowth.{u}) (hs : BarSegment.{u}) :
    ∃ I : ℝ → ℝ, BarRate.{u} I ∧ BarReturn.{u} I := by
  obtain ⟨I,hI⟩ := rateBase h
  have hr := barRate_of_facts h hs hI
  exact ⟨I,hr,returnFromRate h hr⟩

end TetrominoDeposition.Sh.Upright
