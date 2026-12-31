/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Stationary comparison on the envelope
scales. Book, Chapter 20. Adapted from Sh/Scales/StationaryComparison.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairSegment
public import TetrominoDeposition.Sh.UprightScales.PairError
public import TetrominoDeposition.Sh.UprightScales.PairCurrent

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales

open Compare Ages.Diagram

universe u

/-- Stationary comparison, as in Q4e. All three bounds share one constant independent of the clock space. -/
theorem stationaryComparison : StationaryComparison.{u} := by
  intro I g L ν V A f cap E ha hb ht _
  obtain ⟨K,hK,he⟩ := uniform_error I V E ha hb ht
  obtain ⟨C,c,_,_,hc,ht⟩ := ht
  let D := 2 * |tailFactor c (2*C) 1| * (1+5*(K+2))
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨K+2+D,by positivity,?_⟩
  intro Ω _ P _ N H T hT
  have := V.attains.1
  have hB := zero_lt_one.trans_le (E.2.1 T hT).1
  have hh := (E.2.1 T hT).2.1
  have h₁ := he Ω P N H T hT
  have h₂ := coord_bound I V H E hT hK h₁
  have h₃ := current I V H (show 0 < K+2 by positivity) h₂ hB hh hc (ht T hT).2.1
  refine ⟨fun n => (h₂ n).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hd) (by positivity)),
    h₃.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hB.le),?_⟩
  have h₄ : err P N ν T =
      ∫ z, |Speed.grad (run (3/4) (N z.2) full 0 z.1 T) 0 - Upright.Equilibrium.bond N T 0 0 z.2| ∂ν.prod P :=
    integral_congr_ae (delta_eq (ν := ν) I.1 H T)
  exact h₄.symm.trans_le
    (h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hd]) hh.le))

end TetrominoDeposition.Sh.UprightScales
