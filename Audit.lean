/-
The axioms of every result in the tables of the README, and of the three further theorems named there. Run `lake env lean Audit.lean` after `lake build`.
Expected in each line: at most propext, Classical.choice and Quot.sound.
-/
import TetrominoDeposition.Cell.FixedComparison.Closure
import TetrominoDeposition.Cell.FixedScale.Closure
import TetrominoDeposition.Cell.FixedSpaceClosure
import TetrominoDeposition.Endgame.LineOrderClosure
import TetrominoDeposition.FiniteRing.AnchorWidthClosure
import TetrominoDeposition.FiniteRing.RateClassificationClosure
import TetrominoDeposition.FiniteRing.WidthLimit.Closure
import TetrominoDeposition.FixedLine.FixedGain
import TetrominoDeposition.FixedLine.Position
import TetrominoDeposition.Goe.ConstantsClosure
import TetrominoDeposition.Goe.FlatLawClosure
import TetrominoDeposition.Goe.UniverseClosure
import TetrominoDeposition.Graphical.Construction
import TetrominoDeposition.Later.Basic.Attractive
import TetrominoDeposition.Later.Basic.OneMap
import TetrominoDeposition.Later.Basic.RingIndependence
import TetrominoDeposition.Later.CountDepth.Proof
import TetrominoDeposition.Later.ExitUp.Closure
import TetrominoDeposition.Later.Insertion.Proof
import TetrominoDeposition.Later.Transpose.Proof
import TetrominoDeposition.LineVariance.Closure
import TetrominoDeposition.Mix.MixOrder
import TetrominoDeposition.Mix.NoSpatialLimitProof
import TetrominoDeposition.Mix.PowerUpperProof
import TetrominoDeposition.Mix.PowerVelocityProof
import TetrominoDeposition.Mix.SingleVarianceProof
import TetrominoDeposition.Mix.UniformLower.Closure
import TetrominoDeposition.Ring.RcPowersClosure
import TetrominoDeposition.Ring.RcScalesAll
import TetrominoDeposition.Ring.RcScalesClosure
import TetrominoDeposition.Ring.Sign.Closure
import TetrominoDeposition.Ring.VarianceProof
import TetrominoDeposition.TwoPieces.ShOrder

#print axioms TetrominoDeposition.Endgame.lineOrder
#print axioms TetrominoDeposition.Ring.rcPowers
#print axioms TetrominoDeposition.Goe.flatLaw
#print axioms TetrominoDeposition.Goe.flatLawAndVariance
#print axioms TetrominoDeposition.Mix.mixOrder
#print axioms TetrominoDeposition.Later.Crossover.exitUp
#print axioms TetrominoDeposition.Mix.noSpatialLimit
#print axioms TetrominoDeposition.Mix.singleVariance
#print axioms TetrominoDeposition.Cell.fixedComparison
#print axioms TetrominoDeposition.Mix.powerVelocity
#print axioms TetrominoDeposition.Ring.ringVariance
#print axioms TetrominoDeposition.Later.Basic.ringIndependence
#print axioms TetrominoDeposition.FiniteRing.anchorWidth
#print axioms TetrominoDeposition.FiniteRing.rateClassification
#print axioms TetrominoDeposition.FiniteRing.widthLimit
#print axioms TetrominoDeposition.LineVariance.heightVarianceOnLine
#print axioms TetrominoDeposition.Ring.ringSign
#print axioms TetrominoDeposition.TwoPieces.shOrder
#print axioms TetrominoDeposition.Mix.powerUpperAll
#print axioms TetrominoDeposition.Mix.uniformLower
#print axioms TetrominoDeposition.FixedLine.fixedGain
#print axioms TetrominoDeposition.FixedLine.positionPower
#print axioms TetrominoDeposition.Cell.fixedSpace
#print axioms TetrominoDeposition.Cell.fixedScale
#print axioms TetrominoDeposition.Ring.rcScales
#print axioms TetrominoDeposition.Later.Basic.attractive
#print axioms TetrominoDeposition.Later.Basic.oneMap
#print axioms TetrominoDeposition.Later.Transpose.oneTimeDuality
#print axioms TetrominoDeposition.Later.countDependence
#print axioms TetrominoDeposition.Later.insertionSize
#print axioms TetrominoDeposition.Goe.lineConstants
#print axioms TetrominoDeposition.Goe.flatParametersAt
#print axioms TetrominoDeposition.Graphical.graphicalConstruction
