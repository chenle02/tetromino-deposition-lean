/- Le Chen. U7 candidate, CM2. -/
module

public import TetrominoDeposition.Goe.CandidateMeanTarget
import TetrominoDeposition.Goe.CandidateMeanJoint
import TetrominoDeposition.Goe.CandidateMeanMoments

public section

namespace TetrominoDeposition.Goe.FlatTransfer

theorem covarianceConvergence : CovarianceConvergence :=
  jointToCovariance jointGainConvergence

end TetrominoDeposition.Goe.FlatTransfer
