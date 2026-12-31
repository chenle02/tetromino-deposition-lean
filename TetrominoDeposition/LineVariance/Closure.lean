/-
Le Chen. T:line-variance at the target. Book, Chapter 1.
-/
module

public import TetrominoDeposition.EveryJar.ClockLaw
public import TetrominoDeposition.EveryJar.HingeProof
public import TetrominoDeposition.EveryJar.MeetingClosure
public import TetrominoDeposition.EveryJar.RaceClosure
public import TetrominoDeposition.EveryJar.RepeatProof
public import TetrominoDeposition.EveryJar.StoppedClosure
public import TetrominoDeposition.LineVariance.AssemblyProof
public import TetrominoDeposition.LineVariance.LastChange.Closure
public import TetrominoDeposition.LineVariance.SelectedGain.BoxProof
public import TetrominoDeposition.LineVariance.SelectedGain.ChoiceProof
public import TetrominoDeposition.LineVariance.SelectedGain.LocalProof
public import TetrominoDeposition.LineVariance.SelectedGain.SelectedProof
public import TetrominoDeposition.LineVariance.SelectedGain.TransferProof
public import TetrominoDeposition.LineVariance.SelectedSpacing.Closure
public import TetrominoDeposition.LineVariance.AncestorGain.Closure
public import TetrominoDeposition.LineVariance.SummedGain.PriceSumProof
public import TetrominoDeposition.LineVariance.LineLowerBound.Closure
public import TetrominoDeposition.LineVariance.CountLowerProof
public import TetrominoDeposition.LineVariance.PoissonUpperProof
public import TetrominoDeposition.LineVariance.PoissonVarianceProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.LineVariance

open EveryJar

/-- For every joint mark law, the flat height at the origin has a finite
second moment and satisfies E:line-variance and E:every-jar. -/
public theorem heightVarianceOnLine.{u} : HeightVarianceOnLine.{u} := by
  -- C4 supplies C6 with the repetitions along the stopped comparison.
  have repeats : JarRepeats.{u} :=
    jarRepeatsSupply jar_reward jarAncestry.{u}.1 jarAncestry.{u}.2.1
      jarCandidates.{u}.1 jarStoppedComparison.{u}.2.1 jarStoppedComparison.{u}.2.2.1
  have meeting : JarMeeting.{u} := jarMeeting_of jarCandidates jarStoppedComparison repeats

  -- C11 uses the deterministic gain, the word law and the records at universe zero.
  have gain : JarWordGain :=
    (jarHingeSupply.{0} lineModel jarRace jar_word_law jar_reassignment jar_paired_words).1
  have letters : SelectedGain.LocalLetters :=
    SelectedGain.localFromRules jar_offsets jarAncestry.{0}.1 jar_cut_choice jar_next_cut
  have detection : SelectedGain.BoxDetection :=
    SelectedGain.detectionFromSearch jarAncestry.{0}.2.1 jarRace.2.1 jarRace.2.2 jar_word_law gain
  have transfer : SelectedGain.WordTransfer :=
    SelectedGain.transferFromLocal letters jar_offsets jar_cut_choice gain
  have change : LastChange.WordChange :=
    LastChange.changeFromRules jar_offsets jar_reward jar_cut_choice jar_next_cut jarRace.1 gain
  have gaps : AncestorGain.SelectedGaps :=
    SelectedGain.selectedFromChange detection transfer (SelectedGain.choiceFromTransfer letters transfer)
      change SelectedSpacing.jarSpacing.{0}.2.1

  -- The assembly uses the hinge and spacing estimates on the original space.
  exact lineVarianceAssembly finiteSecondMoment lineModel countLowerBounds poissonUpper
    poissonVarianceTransfer meeting jarRace jar_word_law jar_reassignment jar_paired_words
    jarHingeSupply gaps SelectedSpacing.jarSpacing AncestorGain.priceFromGaps SummedGain.priceSum LineLowerBound.varianceFromPrices

end TetrominoDeposition.LineVariance
