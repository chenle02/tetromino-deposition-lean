/-
Le Chen. T:line-variance (c). S:jar-parent, E:jar-mass, E:jar-ancestors, Book, Chapter
13.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.Paths
public import TetrominoDeposition.EveryJar.Ancestry.Readers
public import TetrominoDeposition.EveryJar.Ancestry.Mass

public section

namespace TetrominoDeposition.EveryJar

open Ancestry

theorem jarAncestry.{u} : JarAncestry.{u} :=
  ⟨parent_rule, parentPaths, parentReaders,
    mass_of_paths parentPaths parentReaders (finite_range parentPaths)⟩

end TetrominoDeposition.EveryJar
