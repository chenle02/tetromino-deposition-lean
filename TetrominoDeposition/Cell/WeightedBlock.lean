/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.WeightScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

open scoped Topology

variable [IsProbabilityMeasure μ]

theorem weighted_block (h : Inputs μ P N B) (hμ : 0 < μ {g | interacting g})
    (side : EndFixed) (u : ℝ) (hη : 0 < η) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧
      ∀ᶠ T : ℕ in atTop,
        let b := ⌊δ*T⌋₊
        let W := blockWeight N B side u θ b T
        0 < T ∧ 0 < b ∧ δ*T/2 ≤ (b : ℝ) ∧ Integrable W P ∧
          (∫ ω, W ω ∂P) < Real.exp (θ * (lineSpeed P N B side u+2*η)) := by
  let v := lineSpeed P N B side u
  obtain ⟨δ,hδ,hδ',hv⟩ := (speedWindow μ hμ Ω P N B h).2 side u η hη
  obtain ⟨θ,hθ,hb⟩ := choose_price hδ hη v
  refine ⟨δ,θ,hδ,hδ',hθ,?_⟩
  have hl := ((hv.mul_const (highCost δ θ u)).const_add
    (baseCost δ θ (v+η))).add (deep_limit δ)
  rw [zero_mul,add_zero,add_zero] at hl
  filter_upwards [block_dimensions hδ hδ',tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*(1+θ*(1+|u|)))),hl.eventually (gt_mem_nhds hb)]
    with T ht he hlim
  obtain ⟨hp,hw,hd,hT⟩ := ht
  obtain ⟨hi,hu⟩ := weight_integral h side (v+η) hδ hθ he hw hd hT
  exact ⟨hp,hw,hd,hi,hu.trans_lt hlim⟩

end TetrominoDeposition.Cell
