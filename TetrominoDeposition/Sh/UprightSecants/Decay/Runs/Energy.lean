/- Le Chen. I4b, following SQ1 Q5d (b). Dyadic energies for the pinned square profile.
Adapted from Ages/GapJensenEnergy. Adapted from Sh/Decay/Runs/Energy.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.PartsTarget
public import TetrominoDeposition.Ages.GapJensenBound
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic

open Graphical Ages.Diagram

/-- Only the spatial law is needed for the mesh argument. -/
structure Pinned (ν : Measure (Profile ℝ)) : Prop where
  prob : IsProbabilityMeasure ν
  zero : ∀ᵐ p ∂ν, p 0 = 0
  int : ∀ i, Integrable (fun p => p i) ν
  repin : ∀ i, HasLaw (fun p => Ages.repin (shift i p)) ν ν

variable {ν : Measure (Profile ℝ)}

lemma gap_slope_integrable (hν : Pinned ν) (b : ℝ) (n : ℕ) :
    Integrable (gapSlope b n) ν := (hν.int (2^n)).div_const _

lemma gap_energy_integrable (hν : Pinned ν) (b : ℝ) (n : ℕ) :
    Integrable (fun P => gapRoot (gapSlope b n P)) ν := by
  have := hν.prob
  have hi := gap_slope_integrable hν b n
  have hm : AEMeasurable (fun P => Real.sqrt (1+gapSlope b n P ^ 2)) ν :=
    (aemeasurable_const.add (hi.aemeasurable.pow_const 2)).sqrt
  refine ((integrable_const (1:ℝ)).add hi.abs).mono' hm.aestronglyMeasurable ?_
  filter_upwards with P
  rw [Real.norm_of_nonneg (gap_root_nonneg _)]
  exact gap_root_le _

lemma gap_energy_le (hν : Pinned ν) (b : ℝ) (n : ℕ) :
    gapEnergy ν b n ≤ 1 + ∫ P, |gapSlope b n P| ∂ν := by
  have := hν.prob
  have hi := (gap_slope_integrable hν b n).abs
  have ha : Integrable (fun P => 1 + |gapSlope b n P|) ν := (integrable_const _).add hi
  refine (integral_mono (gap_energy_integrable hν b n) ha (fun _ => gap_root_le _)).trans_eq ?_
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]

lemma gap_energy_nonneg (ν : Measure (Profile ℝ)) (b : ℝ) (n : ℕ) :
    0 ≤ gapEnergy ν b n := integral_nonneg fun _ => gap_root_nonneg _

lemma gap_increment_energy (hν : Pinned ν)
    (b : ℝ) (n : ℕ) (i : ℤ) :
    Integrable (fun P => gapRoot (gapIncrement b n i P)) ν ∧
    (∫ P, gapRoot (gapIncrement b n i P) ∂ν) = gapEnergy ν b n := by
  have hi := gap_energy_integrable hν b n
  have hh := (hν.repin i)
  simpa only [Function.comp_def,gap_increment_shift,gapEnergy] using
    And.intro (hh.integrable_comp hi) (hh.integral_comp hi.aestronglyMeasurable)

lemma gap_average_energy (hν : Pinned ν)
    (b : ℝ) (n : ℕ) (i : ℤ) :
    let F := fun P => gapAverage (gapIncrement b n i P) (gapIncrement b n (i+2^n) P)
    Integrable F ν ∧ (∫ P, F P ∂ν) = gapEnergy ν b n := by
  obtain ⟨hi,he⟩ := gap_increment_energy hν b n i
  obtain ⟨hi',he'⟩ := gap_increment_energy hν b n (i+2^n)
  refine ⟨(hi.add hi').div_const _,?_⟩
  dsimp only [gapAverage]
  rw [integral_div,integral_add hi hi',he,he']
  ring

end TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic
