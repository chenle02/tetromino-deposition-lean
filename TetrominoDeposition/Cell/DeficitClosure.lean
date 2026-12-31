/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.DyadicLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

lemma twice_mean (h : MarkedClocks α P N B) (u : ℝ) (z : ℤ) (t : Time) :
    let m := cellMean P N (marks ∘ B) u z
    0 ≤ m (t+t)-2*m t := by
  intro m
  refine sub_nonneg.mpr ?_
  have he : m t = cellMean P N (marks ∘ B) u 0 t :=
    (same_score (cell_inputs h) .output u t z).integral_eq
  rw [he]
  simpa only [Nat.cast_ofNat,two_mul,m,cellMean] using
    multiple_mean (cell_inputs h) .output u t 2 z

/-- Two-block excess and speed deficit, with the same constant over
all sites and all clock inputs at a fixed positive sticky fraction. -/
theorem scoreDeficit.{v} : ScoreDeficit.{v} := by
  intro α ha U hU
  let C := 24*gainBound α U
  have hd := zero_lt_one.trans_le (gainBound_ge α hU)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨4*C,by positivity,?_⟩
  intro Ω _ P _ N B h u hu z t m v
  have hi := cell_inputs h
  have hb (r : Time) : m (r+r) - 2*m r ≤ C * biasScale r :=
    doubling_bound hd r (fun _ hθ he => doubling_exp h ha hu hθ he z r)
  refine ⟨⟨twice_mean h u z t,(hb t).trans ?_⟩,sub_nonneg.mpr ?_,?_⟩
  · linarith only [mul_pos hc (biasScale_pos t)]
  · rw [mul_comm]
    exact mean_below_speed hi .output u z t
  · exact deficit_of_doubling (m:=m) hc hb
      (lineScore_mean hi z (initialWindow 0) .output u).2.1
      (meanRatio_limit hi .output u z) t

end TetrominoDeposition.Cell
