/-
Le Chen. A bounded mean squared width contributes zero to a variance rate. Book, Chapters 1
and 17.
-/
module

public import TetrominoDeposition.Ring.MeanRates.Target
public import TetrominoDeposition.Ring.SpreadClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {S : Type*} [MeasurableSpace S]
  {ι : Type*} {l : Filter ι} {rate : ℝ}

/-- The denominator is either the number of launches or the physical
time. It needs to be positive only eventually. -/
lemma mean_rate_of_spread (P : Measure S) (μ : Measure Mark)
    (H : ι → S → Surface L) (d : ι → ℝ)
    (hd : Tendsto d l atTop)
    (hs : ∀ i, Statistics P (H i)) (hb : ∀ i, Spread μ P (H i))
    (hc : Tendsto (fun i => variance (fun ω => H i ω 0) P / d i) l (𝓝 rate)) :
    (∀ i, MemLp (mean ∘ H i) 2 P) ∧
      Tendsto (fun i => variance (mean ∘ H i) P / d i) l (𝓝 rate) := by
  let w := fun i => ∫ ω, widthSq (H i ω) ∂P
  have hw : Tendsto (fun i => w i / d i) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hd.const_div_atTop (rangeBound L μ)) ?_ ?_
    · filter_upwards [hd.eventually (eventually_ge_atTop 0)] with i hi
      exact div_nonneg (integral_nonneg fun ω => widthSq_nonneg (H i ω)) hi
    · filter_upwards [hd.eventually (eventually_ge_atTop 0)] with i hi
      exact div_le_div_of_nonneg_right ((hb i).2.2.1.trans (hb i).2.2.2) hi
  refine ⟨fun i => (hs i).2.2.2.1, ?_⟩
  have h := hc.sub hw
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  rw [(hs i).2.2.2.2.2, add_div, add_sub_cancel_left]

end TetrominoDeposition.Ring
