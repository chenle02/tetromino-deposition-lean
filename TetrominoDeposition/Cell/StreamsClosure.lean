module

public import TetrominoDeposition.Cell.SiteRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The paths read from the original marked realization have the joint
independence, increment laws and jump descriptions in S:tt-paths. -/
theorem independentStreams : IndependentStreams := by
  refine ⟨decomposition, ?_⟩
  intro α Ω _ P _ N B h
  refine ⟨fun p => channel_meas h p.1 p.2, channels_independent h,
    fun p => stream_steps h p.1 p.2, fun p _ _ hst => stream_law h p.1 p.2 hst, ?_, ?_⟩
  · filter_upwards [regular_ae h.1] with ω hr
    exact ⟨hr, fun e => (decomposition _ hr (B ω) |>.2 e).1⟩
  · intro t
    have h₀ : ∀ᵐ ω ∂P, ∀ i, ¬ ring (N ω) i t := ae_all_iff.mpr fun i => quiet_at h.1 i t
    filter_upwards [regular_ae h.1, h₀] with ω hr hω
    exact fun i => ⟨hω i, fun e hj => hω i ((stream_ring hr (B ω) e).mp hj).1⟩

end TetrominoDeposition.Cell
