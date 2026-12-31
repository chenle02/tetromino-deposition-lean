module

public import TetrominoDeposition.Ring.Walk
public import TetrominoDeposition.Ring.Observe
public import TetrominoDeposition.Ring.PairLaw
public import TetrominoDeposition.Ring.Uniform

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

theorem clock_law (ha : Admissible L μ) (h : Inputs μ P N B) :
    ClockLaw μ P N B (anchor (L:=L)) := by
  let C := sites L ∘ N
  let K := total ∘ C
  have mk : Measurable K := (total_meas L).comp ((sites_meas L).comp h.1.1)
  obtain ⟨hx,hkx⟩ := uniform_anchors L h
  obtain ⟨hz,hkz,hm⟩ := pair_law h (anchor_meas L) hx hkx mk (total_law L h.1)
  refine ⟨sites_independent L h.1, ?_, mk, total_steps L h.1,
    fun _ _ hst => total_increment_law L h.1 hst, hz,hkz,fun t => ?_⟩
  · filter_upwards [regular_ae h.1] with ω hn using ⟨hn,histogram hn⟩
  · have ht := total_law L h.1 t
    exact ⟨ht,hm t,statistics_height (wordDynamics ha.1) ha hz (T:=fun ω => K ω t) mk.eval
      (hkz.comp (measurable_pi_apply t) measurable_id) (poisson_memLp mk.eval ht)⟩

/-- The ring model and clocks, with statistics at fixed count and in physical time. Book, Chapter
17. -/
theorem modelAndClocks.{u} : ModelAndClocks.{u} := by
  intro L _ hL
  have hw := wordDynamics hL
  refine ⟨hw,cell_admissible hL,anchor,anchor_meas L,?_⟩
  intro μ _ ha
  refine ⟨inputs_exist μ,?_⟩
  intro S _ P _
  exact ⟨fun _ hz => statistics_fixed hw ha hz,fun _ _ h => clock_law ha h⟩

end TetrominoDeposition.Ring
