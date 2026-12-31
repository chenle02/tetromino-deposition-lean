/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceSites
public import TetrominoDeposition.Cell.FixedVarianceMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

universe u

lemma upper {α : unitInterval} {v B : ℝ → ℝ} (hl : Tendsto B atTop atTop)
    (hd : DirectionBounds.{u} α v B) :
    ∃ C t₂ : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
      MarkedClocks α P N M → ∀ t : Time, t₂ ≤ (t:ℝ) → ∀ y : ℤ,
        let X := fun ω => S N M t y ω - (t:ℝ) * velocity P N (marks ∘ M) 0
        0 < B t ∧ Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) ≤ C * B t ^ 2 := by
  obtain ⟨t₀,A,a,hA,ha,h⟩ := hd
  have hw := zero_lt_one.trans_le (weight_one A a)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hl.eventually_gt_atTop 0)
  refine ⟨2 * weight A a,max T t₀,by positivity,?_⟩
  intro Ω _ P _ N M hm t ht y
  obtain ⟨hv,_,htail⟩ := h Ω P N M hm
  have hb := hT _ ((le_max_left _ _).trans ht)
  rw [hv]
  refine ⟨hb, second ((site_integrable hm t y).aemeasurable.sub aemeasurable_const)
    hA ha hb ?_⟩
  intro z hz
  let E := {x : ℝ | z * B t < |x - (t:ℝ)*v 0|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have he := congrArg ENNReal.toReal ((site_law hm t y).measure_mem_eq hE)
  exact he.trans_le (htail t ((le_max_right _ _).trans ht) t le_rfl z hz)

end FixedVariance

end TetrominoDeposition.Cell
