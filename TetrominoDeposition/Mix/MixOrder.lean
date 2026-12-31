/-
Le Chen. T:mix-order in full, without hypotheses: at every sticky fraction in
[0,1] the models exist, and one choice of c, C, s₀, h₀, made before the fraction, serves all
seven clauses. The join of the models, the positive fractions, the limits in the fraction and
the five halves at fraction zero. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Mix.FullOrderTarget
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.FullOrder.Deficit
import TetrominoDeposition.Mix.FullOrder.Gain
import TetrominoDeposition.Mix.FullOrder.Norm
import TetrominoDeposition.Mix.FullOrder.Tail
import TetrominoDeposition.Mix.FullOrder.Variance
import TetrominoDeposition.Mix.Models
import TetrominoDeposition.Mix.PositiveOrderClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

universe u

/-- **Unit B of milestone 4**, from its five halves: the positive fractions and the limits in the
fraction give the seven clauses at every fraction. -/
theorem fullOrderSupply : FullOrderSupply.{u} :=
  fullOrder_of varianceZero speedGainZero deficitZero scoreTailZero scoreNormZero

/-- **The seven clauses of T:mix-order** at every fraction in [0,1], with one choice of constants
made before the fraction. -/
theorem fullOrder : FullOrder.{u} :=
  fullOrderSupply positiveOrder Frac.fractionLimits

/-- **T:mix-order of the book, in full.** -/
theorem mixOrder : MixOrderTarget.{u} :=
  ⟨modelsExist, fullOrder⟩

end TetrominoDeposition.Mix
