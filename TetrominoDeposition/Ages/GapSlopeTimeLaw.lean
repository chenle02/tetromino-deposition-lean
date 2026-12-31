/-
Le Chen. The stationary current has the same distribution at every site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
public import TetrominoDeposition.Ages.StationaryProfileShift
import TetrominoDeposition.Cell.ScoreFieldLaw
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ} (G : X.GapSetup ν cap)

include G in
lemma current_law (t : ℝ) (i : ℤ) :
    IdentDistrib (X.current t i) (X.current t 0) (ν.prod X.law) (ν.prod X.law) := by
  have hg : ∀ᵐ z ∂ν.prod X.law, good (X.N z.2) ∧ exactDepth (X.N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (search_event X.clocks.1)
  let f := fun z => X.profileFlow t 0 z - t*X.speed 0
  have hm : Measurable f := (X.profileFlow_measurable t 0).sub measurable_const
  have he (j : ℤ) : IdentDistrib (X.current t j)
      (f ∘ Prod.map id (fun ω => (X.N ω,marks (X.B ω))))
      (ν.prod X.law) (ν.prod X.law) := by
    have hl := (stationary_inputs G.inv j).comp hm
    refine IdentDistrib.trans (IdentDistrib.symm (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_)) hl
    filter_upwards [hg] with z hz
    have hs := profileFlow_shift G.line hz.1 hz.2 t j 0 z.1
    rw [zero_add] at hs
    exact congrArg (fun r => r - t*X.speed 0) hs
  exact (he i).trans (he 0).symm

end TetrominoDeposition.Ages.Diagram.GapSetup
