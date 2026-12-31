/- Le Chen. X1b. The age input of FromParts, with X1a and Q0 explicit. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.AgeFromChange
public import TetrominoDeposition.Sh.VacancyLaws.Telescope
public import TetrominoDeposition.Sh.VacancyLaws.Domination
public import TetrominoDeposition.Sh.VacancyLaws.Joint

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory
universe u

theorem ageLaw (hv : AnchorVacancy) (hq : AnchorLayer.{u})
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (hN : Clocks P N) (T : Time) (ht : 0 < T)
    (A B : Sources) (hs : Separated A B) : AgeLaw P N T A B :=
  ageFromChange hv hq telescope domination meanChange Ω P N hN T ht A B hs
    (joint hv T ht A B hs).1

end TetrominoDeposition.Sh.Vacancy
