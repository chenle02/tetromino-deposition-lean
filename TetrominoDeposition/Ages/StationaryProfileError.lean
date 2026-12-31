/-
Le Chen. The discrepancy between the stationary and flat gradients has the same law at every
site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryProfileShift
public import TetrominoDeposition.Ages.ScoreLaw
public import Mathlib.MeasureTheory.Integral.Prod
import TetrominoDeposition.Cell.ScoreFieldLaw
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)} {t : ℝ}

lemma stationary_gradient_law (h : LineInput.{v}) (hv : X.Invariant ν) (t : ℝ) (i : ℤ) :
    IdentDistrib (fun z : Profile ℝ × Ω =>
      X.evolve t z.1 z.2 (i+1) - X.evolve t z.1 z.2 i - X.gradient 0 t 0 i z.2)
      (fun z : Profile ℝ × Ω =>
        X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2)
      (ν.prod X.law) (ν.prod X.law) := by
  have hg : ∀ᵐ z ∂ν.prod X.law, good (X.N z.2) ∧ exactDepth (X.N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (search_event X.clocks.1)
  have he (j : ℤ) : IdentDistrib (fun z : Profile ℝ × Ω =>
      X.evolve t z.1 z.2 (j+1) - X.evolve t z.1 z.2 j - X.gradient 0 t 0 j z.2)
      (X.profileBond t ∘ Prod.map id (fun ω => (X.N ω,marks (X.B ω))))
      (ν.prod X.law) (ν.prod X.law) := by
    have hl := (stationary_inputs hv j).comp (X.profileBond_measurable t)
    refine IdentDistrib.trans (IdentDistrib.symm (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_)) hl
    filter_upwards [hg] with z hz
    exact profileBond_shift h hz.1 hz.2 t j z.1
  simpa only [zero_add] using (he i).trans (he 0).symm

def profileDelta (X : Diagram Ω) (t : ℝ) (i : ℤ) (z : Profile ℝ × Ω) : ℝ :=
  repin (X.evolve t z.1 z.2) i - X.score 0 t 0 i z.2

lemma profileDelta_integrable (h : LineInput.{v}) (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (ht : 0 ≤ t) (i : ℤ) :
    Integrable (X.profileDelta t i) (ν.prod X.law) := by
  let _ := hl.1
  exact ((hv.2 t ht).1.integrable_comp (hv.1 i).1).sub
    ((X.score_integrable h 0 t 0 i).comp_snd ν)

lemma profileDelta_step (X : Diagram Ω) (t : ℝ) (i : ℤ) (z : Profile ℝ × Ω) :
    X.profileDelta t (i+1) z - X.profileDelta t i z =
      X.evolve t z.1 z.2 (i+1) - X.evolve t z.1 z.2 i - X.gradient 0 t 0 i z.2 := by
  unfold profileDelta repin
  rw [← sub_zero (X.gradient 0 t 0 i z.2),← X.score_diff]
  ring

lemma stationary_error_integrable (h : LineInput.{v}) (hl : X.FlatLimit ν)
    (hv : X.Invariant ν) (ht : 0 ≤ t) :
    Integrable (fun z : Profile ℝ × Ω =>
      |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2|) (ν.prod X.law) := by
  have hi := profileDelta_integrable h hl hv ht
  have hh : Integrable (fun z => |X.profileDelta t (0+1) z - X.profileDelta t 0 z|)
      (ν.prod X.law) := ((hi _).sub (hi _)).abs
  simp_rw [profileDelta_step] at hh
  simpa only [zero_add] using hh

end TetrominoDeposition.Ages.Diagram
