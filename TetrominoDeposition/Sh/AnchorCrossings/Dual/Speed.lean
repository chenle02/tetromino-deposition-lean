/- D1. The anchor speed in the deterministic dual, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.PartsTarget
public import TetrominoDeposition.Shells.Dual.Lemmas
import TetrominoDeposition.Sh.EvenProof
import TetrominoDeposition.Sh.Physical
import TetrominoDeposition.Cell.SpeedConvex

@[expose] public section

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing

open Graphical Shells
open Variables (Scales)

universe u

/-- Work on the realization supplied by ForLaw. Both arguments of convexity
and both signs of the tilt refer to this same physical velocity. -/
theorem anchorStanding {g : ℝ → ℝ} {S : Scales} (hg : Cuts.Speed.{u} g)
    (hS : S.Physical g) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N) :
    Dual.Standing S g := by
  have h := physicalInputs Ω P N hN (10,false) (.inl rfl)
  have eq := hg Ω P N hN
  refine ⟨hS,?_,convex_univ,?_⟩
  · intro x
    rw [← eq, ← eq x, mul_neg, evenSpeed.1 Ω P N _ h]
  · intro x _ y _ a b ha hb hab
    have hc := (Cell.speed_convex h .output).2
      (mem_univ (2*x)) (mem_univ (2*y)) ha hb hab
    simp only [smul_eq_mul] at hc ⊢
    rw [← eq, ← eq x, ← eq y, show 2*(a*x+b*y) = a*(2*x)+b*(2*y) by ring]
    unfold Cell.velocity
    linarith only [hc]

end TetrominoDeposition.Sh.Crossing
