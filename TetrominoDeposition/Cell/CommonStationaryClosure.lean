/-
Le Chen. One stationary law for all clock spaces at a positive fraction. Book, Chapter 14 at
slope zero, and Chapter 15. Statements.
-/
module

public import TetrominoDeposition.Cell.CommonStationaryTarget
public import TetrominoDeposition.Cell.StationaryPhysical
public import TetrominoDeposition.Speed.StrictSpeedClosure
public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical Ages

universe u

namespace CommonStationary

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The pinned flat heights at one age have the same averages on every diagram
at the same fraction. -/
lemma flat_average_same (X : Diagram Ω) (Y : Diagram Ω') (hα : X.α = Y.α)
    {F : Profile ℝ → ℝ} (hF : Continuous F) (t : ℝ) :
    (∫ ω, F (repin (fun i => X.score 0 t 0 i ω)) ∂X.law) =
      ∫ ω, F (repin (fun i => Y.score 0 t 0 i ω)) ∂Y.law := by
  have hd : X.d = Y.d := by simp only [Diagram.d, hα]
  have hr : X.drift = Y.drift := by simp only [Diagram.drift, hd, hα]
  have hs : X.slab 0 t = Y.slab 0 t := by simp only [Diagram.slab, Diagram.physical, hα]
  let R : ScoreField → Profile ℝ := fun f i =>
    X.d * (f i (X.slab 0 t) .output (0 / X.d)).1 - X.drift * t
  have hR : Measurable R := Measurable.of_eval fun i =>
    ((measurable_id.eval.eval.eval.eval.fst).const_mul X.d).sub_const _
  have hp : Measurable (repin : Profile ℝ → Profile ℝ) := Measurable.of_eval fun i =>
    (measurable_pi_apply i).sub (measurable_pi_apply 0)
  have h := (((Diagram.score_field_same X Y hα).comp hR).comp hp).comp hF.measurable
  have e : ∀ ω, (fun i => Y.score 0 t 0 i ω) = R (scores (Y.N ω) (marks (Y.B ω))) := fun ω => by
    funext i
    simp only [Diagram.score, R, hd, hr, hs]
    rfl
  simp only [e]
  exact h.integral_eq

/-- A flat limit on one diagram is a flat limit on every diagram at the same
fraction, along the same times. -/
lemma flatLimit_same (X : Diagram Ω) (Y : Diagram Ω') (hα : X.α = Y.α)
    {ν : Measure (Profile ℝ)} (h : X.FlatLimit ν) : Y.FlatLimit ν := by
  obtain ⟨hp, h0, T, hT, hTt, hlim⟩ := h
  refine ⟨hp, h0, T, hT, hTt, fun F hF hb hl => ?_⟩
  have h1 := hlim F hF hb hl
  simp only [flat_average_same X Y hα hF] at h1
  exact h1

end CommonStationary

/-- Flat limits exist on every diagram, and each of them is invariant. -/
theorem stationaryInputs : StationaryInputs.{u} := by
  intro Ω _ X
  obtain ⟨-, -, -, -, hL, hZ⟩ := Speed.stationaryGradients.{u}
  refine ⟨?_, fun ν hν => ?_⟩
  · obtain ⟨ν, hν⟩ := (hL Ω X 0).1
    exact ⟨ν, (hZ Ω X ν).1.mp hν⟩
  · exact (hZ Ω X ν).2.mp
      ((hL Ω X 0).2 (Speed.zeroNotAffine.{u} Ω X) ν ((hZ Ω X ν).1.mpr hν)).1

/-- One law, before the clock space, for every diagram at the fraction. -/
theorem commonStationary : CommonStationary.{u} := by
  intro α hα
  obtain ⟨Ω₀, _, P, hP, N, M, hM⟩ := bits_exist.{u} α
  let X₀ : Diagram Ω₀ := ⟨α, hα, P, hP, N, M, hM⟩
  obtain ⟨ν, hν⟩ := (stationaryInputs.{u} Ω₀ X₀).1
  refine ⟨ν, fun Ω _ X hX => ?_⟩
  have h1 : X.FlatLimit ν := CommonStationary.flatLimit_same X₀ X hX.symm hν
  have h2 : X.Invariant ν := (stationaryInputs.{u} Ω X).2 ν h1
  exact ⟨h1, h2, StationaryPhysicalProof.stationaryPhysical X h1 h2⟩

end TetrominoDeposition.Cell
