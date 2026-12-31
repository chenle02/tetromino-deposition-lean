/- Le Chen. X1b. Assembly of the square vacancy laws. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.PartsTarget

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Sh.Vacancy
open Anchor

universe u

/-- Use the same price identity for physical columns and for arbitrary separated lists. -/
theorem fromParts : FromParts.{u} := by
  intro hv hq hf hj ha hm hp hc
  refine ⟨hf, hj, ?_⟩
  intro Ω _ P _ N hn T ht
  have prices (A B : Sources) (hs : Separated A B) : PriceLaw P N T A B :=
    hp hv hq Ω P N hn T ht A B hs (hj T ht A B hs).1 (ha Ω P N hn T ht A B hs)
  refine ⟨hc hq Ω P N hn T ht prices, ?_⟩
  intro A B hs
  exact ⟨ha Ω P N hn T ht A B hs, prices A B hs, hm Ω P N hn T ht A B hs⟩

end TetrominoDeposition.Sh.Vacancy
