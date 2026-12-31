/- Le Chen. X1b. Price and meeting identities on the square anchor line. -/
module

public import TetrominoDeposition.Sh.AnchorProof
public import TetrominoDeposition.Sh.Vacancy.Closure
public import TetrominoDeposition.Sh.VacancyLaws.PartsProof
public import TetrominoDeposition.Sh.VacancyLaws.AgeLaw
public import TetrominoDeposition.Sh.VacancyLaws.PriceFromAge
public import TetrominoDeposition.Sh.VacancyLaws.PhysicalFromPrice

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Sh
open Vacancy

theorem anchorVacancyLaws.{u} : AnchorVacancyLaws.{u} :=
  fromParts anchorVacancy anchorLayer firstMerger (joint anchorVacancy)
    (ageLaw anchorVacancy anchorLayer) meetingLaw priceFromAge physicalFromPrice

end TetrominoDeposition.Sh
