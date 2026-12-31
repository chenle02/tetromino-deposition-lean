/-
Le Chen. Fixed-width maxima and the block comparison in physical time. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpreadClosure

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_peak {H : Ω → Surface L} (hs : Statistics P H) :
    Integrable (fun ω => peak (H ω)) P := by
  have hi (x : ZMod L) (_ : x ∈ Finset.univ) :
      Integrable (fun ω => |H ω x|) P :=
    ((hs.2.2.1 x).integrable one_le_two).abs
  refine (integrable_finsetSum _ hi).mono' (measurable_peak.comp hs.1).aestronglyMeasurable ?_
  filter_upwards with ω
  obtain ⟨x, hx⟩ := peak_attained (H ω)
  change ‖peak (H ω)‖ ≤ ∑ z, |H ω z|
  rw [Real.norm_eq_abs, hx]
  exact Finset.single_le_sum (f := fun z => |H ω z|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ x)

/-- Take the limit with the width fixed. The sum of the finitely many
mean absolute column errors controls the error at a maximizing site. -/
lemma mean_peak_limit {H : Time → Ω → Surface L} {v : ℝ}
    (hs : ∀ t, Statistics P (H t))
    (hc : ColumnsLimit P H (fun t => (t : ℝ)) v) :
    Tendsto (fun t : Time => (∫ ω, peak (H t ω) ∂P) / (t : ℝ)) atTop (𝓝 v) := by
  let E (x : ZMod L) (t : Time) (ω : Ω) := |H t ω x / (t : ℝ) - v|
  have he : Tendsto (fun t => ∑ x, ∫ ω, E x t ω ∂P)
      atTop (𝓝 (∑ _x : ZMod L, (0 : ℝ))) :=
    tendsto_finsetSum _ fun x _ => (hc.2 x).2
  rw [Finset.sum_const_zero] at he
  have hi (t : Time) : Integrable (fun ω => peak (H t ω) / (t : ℝ)) P :=
    (integrable_peak (hs t)).div_const _
  suffices Tendsto (fun t : Time => ∫ ω, peak (H t ω) / (t : ℝ) ∂P) atTop (𝓝 v) by
    simpa only [integral_div] using this
  refine mean_of_l1 hi ?_
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun t => ?_) he
  have hx (x : ZMod L) (_ : x ∈ Finset.univ) : Integrable (E x t) P :=
    (((hc.2 x).1 t).sub (integrable_const v)).abs
  rw [← integral_finsetSum _ hx]
  refine integral_mono (((hi t).sub (integrable_const v)).abs)
    (integrable_finsetSum _ hx) fun ω => ?_
  obtain ⟨x, h⟩ := peak_attained (H t ω)
  change |peak (H t ω) / (t : ℝ) - v| ≤ ∑ z, E z t ω
  rw [h]
  exact Finset.single_le_sum (f := fun z => E z t ω)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

end TetrominoDeposition.Ring.SpeedGaps
