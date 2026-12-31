/-
Le Chen. T:line-variance (c), L:jar-meeting and E:jar-meeting. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.AncestryClosure
public import TetrominoDeposition.EveryJar.FrequentTimeProof
public import TetrominoDeposition.EveryJar.Meeting.Bound

public section

namespace TetrominoDeposition.EveryJar

theorem jarMeeting_of.{u} (hc : JarCandidates.{u}) (hs : JarStoppedComparison.{u})
    (hr : JarRepeats.{u}) : JarMeeting.{u} :=
  Meeting.of_inputs jarAncestry hc hs hr jarTimeBound

end TetrominoDeposition.EveryJar
