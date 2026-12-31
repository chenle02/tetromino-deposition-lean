/- Le Chen. Candidate half of L:goe-drift. Both U6 inputs are proved. -/
module

public import TetrominoDeposition.Goe.FlatFromReferenceLinks
import TetrominoDeposition.Goe.CandidateMeanClosure
import TetrominoDeposition.Goe.Drift.Closure

public section

namespace TetrominoDeposition.Goe.FlatTransfer

theorem candidateMean : CandidateMean :=
  candidateMeanOfDrift stepTail_holds drift_holds

end TetrominoDeposition.Goe.FlatTransfer
