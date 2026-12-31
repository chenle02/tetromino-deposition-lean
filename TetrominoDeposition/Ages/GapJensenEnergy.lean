/-
Le Chen. The average adjacent cost has the same expectation as the cost of the first
increment. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapJensenPoint
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ν : Measure (Profile ℝ)}

lemma gap_slope_integrable (hv : X.Invariant ν) (b : ℝ) (n : ℕ) :
    Integrable (gapSlope b n) ν := (hv.1 (2^n)).1.div_const _

lemma gap_energy_integrable (hl : X.FlatLimit ν) (hv : X.Invariant ν) (b : ℝ) (n : ℕ) :
    Integrable (fun P => gapRoot (gapSlope b n P)) ν := by
  let _ := hl.1
  have hi := gap_slope_integrable hv b n
  have hm : AEMeasurable (fun P => Real.sqrt (1+gapSlope b n P ^ 2)) ν :=
    (aemeasurable_const.add (hi.aemeasurable.pow_const 2)).sqrt
  refine ((integrable_const (1:ℝ)).add hi.abs).mono' hm.aestronglyMeasurable ?_
  filter_upwards with P
  rw [Real.norm_of_nonneg (gap_root_nonneg _)]
  exact gap_root_le _

lemma gap_energy_le (hl : X.FlatLimit ν) (hv : X.Invariant ν) (b : ℝ) (n : ℕ) :
    gapEnergy ν b n ≤ 1 + ∫ P, |gapSlope b n P| ∂ν := by
  let _ := hl.1
  have hi := (gap_slope_integrable hv b n).abs
  have ha : Integrable (fun P => 1 + |gapSlope b n P|) ν := (integrable_const _).add hi
  refine (integral_mono (gap_energy_integrable hl hv b n) ha (fun _ => gap_root_le _)).trans_eq ?_
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]

lemma gap_energy_nonneg (ν : Measure (Profile ℝ)) (b : ℝ) (n : ℕ) :
    0 ≤ gapEnergy ν b n := integral_nonneg fun _ => gap_root_nonneg _

lemma gap_increment_energy (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (b : ℝ) (n : ℕ) (i : ℤ) :
    Integrable (fun P => gapRoot (gapIncrement b n i P)) ν ∧
    (∫ P, gapRoot (gapIncrement b n i P) ∂ν) = gapEnergy ν b n := by
  have hi := gap_energy_integrable hl hv b n
  have hh := (hv.1 i).2.2
  simpa only [Function.comp_def,gap_increment_shift,gapEnergy] using
    And.intro (hh.integrable_comp hi) (hh.integral_comp hi.aestronglyMeasurable)

lemma gap_average_energy (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (b : ℝ) (n : ℕ) (i : ℤ) :
    let F := fun P => gapAverage (gapIncrement b n i P) (gapIncrement b n (i+2^n) P)
    Integrable F ν ∧ (∫ P, F P ∂ν) = gapEnergy ν b n := by
  obtain ⟨hi,he⟩ := gap_increment_energy hl hv b n i
  obtain ⟨hi',he'⟩ := gap_increment_energy hl hv b n (i+2^n)
  refine ⟨(hi.add hi').div_const _,?_⟩
  dsimp only [gapAverage]
  rw [integral_div,integral_add hi hi',he,he']
  ring

end TetrominoDeposition.Ages.Diagram
