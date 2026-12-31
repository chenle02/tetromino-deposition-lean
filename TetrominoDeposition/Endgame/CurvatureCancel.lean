/-
Le Chen. Cancel the covariance of a clipped gain with the new part of the squared increment.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureClipTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {α : unitInterval}
  {d : ℝ≥0} {r t : ℕ}

omit [MeasurableSpace Ω] in
/-- On a good clock section, the second derivative is the same at the
two radii because the functions of the slope are identical. -/
lemma clip_row (hd : 0 < d) (hw : Gaussian.Walk ν d) (hr : 0 < r)
    {ω : Ω} (hn : good (D.N ω)) (hf : MemLp (fun X => clip D t r (ω,X)) 2 ν) :
    row ν d (clip D t r) (2*r) ω = row ν d (clip D t r) r ω := by
  let F := fun X => clip D t r (ω,X)
  have hk : r ≤ 2*r := by omega
  have he : fixedMean ν F (2*r) = fixedMean ν F r := by
    funext p
    exact integral_congr_ae (ae_of_all _ fun X => clip_tilt hk p X)
  unfold row
  rw [fixed_test hd hw (by omega : 0 < 2*r) (clip_section hn t r) hf
      (shifted_clip_int hn hf hk),
    fixed_test hd hw hr (clip_section hn t r) hf (shifted_clip_int hn hf le_rfl)]
  exact congrArg (fun f => (d : ℝ)^2 * deriv (deriv f) 0) he

lemma clip_cancel (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : MarkedClocks α P D.N D.A) (hr : 0 < r)
    (hf : MemLp (clip D t r) 2 (P.prod ν)) :
    covariance (clip D t r) (squareInc (2*r)) (P.prod ν) =
      covariance (clip D t r) (squareInc r) (P.prod ν) := by
  rw [← integral_row hw hf, ← integral_row hw hf]
  refine integral_congr_ae ?_
  filter_upwards [(depth_and_good (cell_inputs hc).1).2,
    hf.integrable_sq.prod_right_ae] with ω hn hi
  exact clip_row hd hw hr hn
    ((memLp_two_iff_integrable_sq (clip_section hn t r).aestronglyMeasurable).mpr hi)

lemma covariance_diff (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hc : MarkedClocks α P D.N D.A) (hr : 0 < r)
    (hg : MemLp (D.gain t 0) 2 (P.prod ν))
    (hf : MemLp (D.gain t 0 - clip D t r) 2 (P.prod ν)) :
    D.gainCov P ν t (2*r) - D.gainCov P ν t r =
      covariance (D.gain t 0 - clip D t r) (squareInc (2*r)) (P.prod ν) -
      covariance (D.gain t 0 - clip D t r) (squareInc r) (P.prod ν) := by
  have hj : MemLp (clip D t r) 2 (P.prod ν) := by
    simpa only [sub_sub_cancel] using hg.sub hf
  rw [covariance_sub_left hg hj (square_mem P hw _),
    covariance_sub_left hg hj (square_mem P hw _), clip_cancel hd hw hc hr hj,
    sub_sub_sub_cancel_right]
  rfl

end TetrominoDeposition.Endgame.Curvature
