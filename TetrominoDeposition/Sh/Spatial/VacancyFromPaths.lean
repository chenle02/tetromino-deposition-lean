/- Le Chen. E:sh-variance-7. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Mean
public import TetrominoDeposition.Sh.Spatial.Vacancy.Rough
import TetrominoDeposition.Sh.VacancyLaws.MeanChange
import TetrominoDeposition.Sh.VacancyLaws.Telescope
import TetrominoDeposition.Sh.VacancyLaws.Domination
import TetrominoDeposition.Sh.VacancyLaws.Joint

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.AnchorMoment

universe u

/-- Integer-price vacancy identity and the pathwise bounds at every winner. -/
theorem vacancyFromPaths : VacancyFromPaths.{u} := by
  intro H
  constructor
  · intro Ω _ P _ N hN t ht n hn a
    have ht' : 0 < t := lt_of_lt_of_le (by norm_num : (0 : Graphical.Time) < 2) ht
    exact Hole.expectation H Sh.Vacancy.telescope Sh.Vacancy.domination Sh.Vacancy.meanChange
      hN ht' hn (Sh.Vacancy.joint anchorVacancy t ht' _ _ (Hole.separate hn)).1 a
  · intro x hx _ t s h n _ a i hi
    exact Hole.pathwise H.paths x hx t s h n a i hi

end TetrominoDeposition.Sh.AnchorMoment
