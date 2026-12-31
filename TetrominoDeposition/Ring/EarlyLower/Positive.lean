/-
Le Chen. Pairwise upper-tail association from the coloured clock field. Book L:rc-early,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Exact
public import TetrominoDeposition.Cell.AssociationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

open Graphical Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- Associate the two increasing field events first. On the one regular
set they are the required upper tails, including for equal sites. -/
lemma tail_pair (hm : MarkedClocks α P N M) (hL : 3 ≤ L) (s t : Time)
    (x y : ZMod L) (a b : ℝ) :
    let H := fun ω => run (sliceWord L (N ω) (M ω) s t) 0
    P {ω | a < H ω x} * P {ω | b < H ω y} ≤ P ({ω | a < H ω x} ∩ {ω | b < H ω y}) := by
  intro H
  let X := Cell.clocksOf N M
  have eq (z : ZMod L) (c : ℝ) : X ⁻¹' above s t z c =ᵐ[P] {ω | c < H ω z} := by
    filter_upwards [regular_ae hm.1] with ω hn
    exact above_iff hL hn (M ω) s t z c
  have h := Cell.increasing_pair hm (above_meas s t x a) (above_meas s t y b)
    (above_increasing P α X s t x a) (above_increasing P α X s t y b)
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,ofReal_measureReal,
    ofReal_measureReal,preimage_inter] at h'
  rw [← measure_congr (eq x a),← measure_congr (eq y b),
    ← measure_congr ((eq x a).inter (eq y b))]
  exact h'

end TetrominoDeposition.Ring.Early
