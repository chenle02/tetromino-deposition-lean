/- Le Chen. X1a. AnchorVacancy at every cut. -/
module

public import TetrominoDeposition.Sh.Vacancy.Endpoints
public import TetrominoDeposition.Sh.Vacancy.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

theorem atCuts : AtCuts := by
  intro n hn T hT A B hs
  constructor
  · intro c hc hi D
    have h : BoundedRows D := bounded hn A B hc hi
    have ho : ∀ b, Sorted D b :=
      ordered hn ⟨(full_span T).1,hc,hi.1,hi.2⟩ hs
    exact ⟨total_at hn A hc hi,total_at hn B hc hi,regular_rows h ho,balance_rows h ho⟩
  exact fun b => ⟨start_value hn T hs b,end_value hn hT A B b⟩

end TetrominoDeposition.Sh.Vacancy

namespace TetrominoDeposition.Sh

/-- The deterministic part of P:sh-vacancy, including the price integral. -/
theorem anchorVacancy : AnchorVacancy := ⟨Vacancy.oneRing,Vacancy.atCuts⟩

end TetrominoDeposition.Sh
