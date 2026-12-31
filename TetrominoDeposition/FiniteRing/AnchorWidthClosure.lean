/-
Le Chen. Criterion for saturation with the rate-one anchor clocks. Book, Chapter 1.
-/
module

public import TetrominoDeposition.FiniteRing.AnchorWidthTarget
public import TetrominoDeposition.FiniteRing.WidthClassificationClosure
public import TetrominoDeposition.Ring.ModelClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

theorem anchorWidth.{u} : AnchorWidth.{u} := by
  intro L _ hL
  obtain ⟨_,_,A,meas,model⟩ := modelAndClocks.{u} L hL
  refine ⟨A,meas,?_⟩
  intro μ _ ha
  obtain ⟨support,width⟩ := widthClassification.{u} L μ ha
  refine ⟨(model μ ha).1,support,?_⟩
  intro Ω _ P _ N B inputs
  have clocks := ((model μ ha).2 Ω P).2 N B inputs
  refine ⟨clocks,?_⟩
  obtain ⟨_,_,mk,_,_,hz,hk,law⟩ := clocks
  obtain ⟨fixed,atCount,physical,atTime⟩ := width Ω P _ hz
  refine ⟨fixed,physical (fun t ω => total (sites L (N ω)) t) ?_,?_⟩
  · intro t
    exact ⟨mk.eval,hk.comp (measurable_pi_apply t) measurable_id,(law t).1⟩
  · intro hp
    refine ⟨fun n => (atCount hp n).1,?_,fun n => (atCount hp n).2⟩
    intro t
    exact atTime hp t _ mk.eval (hk.comp (measurable_pi_apply t) measurable_id) (law t).1

end TetrominoDeposition.FiniteRing
