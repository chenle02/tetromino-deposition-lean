/-
Le Chen. T:goe-flat and C:goe-variance from the comparison with a step evolution and from the
short reference. The assembly has a step
evolution in the place of the reference field.
-/
module

public import TetrominoDeposition.Goe.StepComparisonTarget
import TetrominoDeposition.Goe.AgreeClosure
import TetrominoDeposition.Goe.CandidateClosure
import TetrominoDeposition.Goe.CandidateMeanFinal
import TetrominoDeposition.Goe.ConstantsClosure
import TetrominoDeposition.Goe.FlatFromReferenceEvolution
import TetrominoDeposition.Goe.FlatFromReferenceScale
import TetrominoDeposition.Goe.LatticeClosure
import TetrominoDeposition.Goe.Line.Growth
import TetrominoDeposition.Goe.StationaryBProof
import TetrominoDeposition.Goe.StationaryClosure
import TetrominoDeposition.Goe.UnitChange
import TetrominoDeposition.Goe.VarianceJoin

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Goe

open FlatTransfer

/-- One reference law serves all fractions, clock spaces and sequences of ages. -/
private theorem flatLaw_of_short (equal : StepEqualAtOne) {ρ : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure ρ] (short : ShortLaw ρ) : FlatLaw.{0} ρ := by
  obtain ⟨S, _, Q, _, k, hk, law⟩ := short
  intro α ha v D Λ hv hD hΛ T _ μ _ N A hm H hh
  obtain ⟨hd, hl⟩ := positive_constants lineConstants ha hD hΛ
  refine of_identification latticeTarget candidateTarget ha hv hm hh hd hl ?_
  intro n hp hn dyadic Ω _ P _ K hK lim
  have agree := candidateAgreement α ha v hv T μ N A hm n hp hn Ω P K hK lim
  have evol := evolution (stationaryB lineConstants Line.lineGrowth latticeTarget profileScaling)
    ha hv hD hd hm hp hn hK lim agree
  have mean := candidateMean α ha v D Λ hv hD hΛ hd hl T μ N A hm n hp hn dyadic
    Ω P K hK lim evol
  exact (equal Ω S P Q _ k (Units.unitChange Ω P K D Λ hd hl evol mean) hk).trans law

/-- **T:goe-flat from the short route.** -/
theorem flatLawFromShort : FlatLawFromShort := by
  rintro equal ⟨ρ, hρ, goe, short⟩
  exact ⟨ρ, hρ, goe, flatLaw_of_short equal short⟩

/-- **C:goe-variance from the short route**, with the same law. -/
theorem flatVarianceFromShort : FlatVarianceFromShort := by
  rintro equal ⟨ρ, hρ, goe, short⟩
  have flat := flatLaw_of_short equal short
  refine ⟨ρ, hρ, goe, flat, ?_⟩
  intro α hα v D Λ hv hD hΛ S _ P _ N B hmarks H hH
  exact flatVarianceJoin α hα v D Λ hv hD hΛ S P N B hmarks H hH ρ
    (flat α hα v D Λ hv hD hΛ S P N B hmarks H hH)

end TetrominoDeposition.Goe
