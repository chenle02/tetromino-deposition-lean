/-
Le Chen. Parts A and C of unit F3 together: the `UniformChord` and the two other statements of
part A, from the run at mean velocity below one and the median tail of part B.
-/
module

public import TetrominoDeposition.Mix.JoinSites
public import TetrominoDeposition.Mix.SpeedClosure

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

theorem many_of_run (hR : UniformRun.{v}) : UniformMany.{v} := many_of_join (join_of_run hR)

theorem chord_of_run (hm₀ : MedianTail.{0}) (hm : MedianTail.{v}) (hR : UniformRun.{0}) :
    UniformChord.{v} :=
  chord_of_parts hm₀ hm (join_of_run hR)

end TetrominoDeposition.Mix
