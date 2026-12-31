/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.ExitLoss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma safe_properties (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u b : ℝ)
    (q : ℕ) :
    let G := fun ω => safeGain y u b t q (N ω) (M ω)
    Integrable G P ∧ ∀ ω, 0 ≤ G ω := by
  obtain ⟨hi,hg⟩ := (box_gain_avg h t hy u b).1 q
  simp only [safe_difference N M]
  refine ⟨hi.sub (hi.indicator (exit_meas h _ _ _)),fun ω => ?_⟩
  by_cases he : ω ∈ exitSet (runPair y u b) t N M q
  · rw [indicator_of_mem he,sub_self]
  · rw [indicator_of_notMem he,sub_zero]
    exact hg ω

lemma safe_limit (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u b : ℝ) :
    Tendsto (fun q => ∫ ω, safeGain y u b t q (N ω) (M ω) ∂P) atTop
      (𝓝 (hinge P N M t (y+1) u b - hinge P N M t y u b)) := by
  have hl := gain_loss h t hy u b
  have hc := (box_gain_avg h t hy u b).2.sub hl
  rw [sub_zero] at hc
  refine hc.congr' (Eventually.of_forall fun q => ?_)
  have hi := ((box_gain_avg h t hy u b).1 q).1
  have hm := exit_meas h (runPair y u b) t q
  simp only [safe_difference N M]
  rw [integral_sub hi (hi.indicator hm),integral_indicator hm]

end Competition

end TetrominoDeposition.Cell
