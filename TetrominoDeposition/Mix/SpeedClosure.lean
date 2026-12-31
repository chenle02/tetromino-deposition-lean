/-
Le Chen. Part C of unit F3 assembled: the `UniformChord` from the two inputs that parts A and
B have to prove. Nothing here proves those two inputs.
-/
module

public import TetrominoDeposition.Mix.SpeedJunction
public import TetrominoDeposition.Mix.SpeedExtension
public import TetrominoDeposition.Mix.SpeedJoin
public import TetrominoDeposition.Mix.SpeedBias
public import TetrominoDeposition.Mix.SpeedChord

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- The bias bound from the inputs on the model space. -/
theorem bias_of_parts (hm : MedianTail.{0}) (hj : UniformJoin.{0}) : UniformBias.{v} :=
  bias_of_join (join_of_junction uniformJunction
    (extension_of_grid (mean_of_median hm) (grid_of_join hj)))

/-- P:power-chord uniformly in the fraction, from the median tail and the prescribed join. -/
theorem chord_of_parts (hm₀ : MedianTail.{0}) (hm : MedianTail.{v}) (hj : UniformJoin.{0}) :
    UniformChord.{v} :=
  chord_of_mean (mean_of_median hm) (bias_of_parts hm₀ hj)

end TetrominoDeposition.Mix
