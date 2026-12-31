/- Le Chen. T:width-limit, E:width-limit. Both sampling laws have the same Poisson line limit.
Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Experiments
public import TetrominoDeposition.FiniteRing.WidthLimit.Width

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing

open Graphical LineVariance TetrominoDeposition.Ring

theorem widthLimit.{u,v} : WidthLimit.{u,v} := by
  intro μ _ t Ω _ P _ N B h
  refine ⟨(height_moments h t 0).power 2 (by simp), ?_⟩
  intro m hm L ha S _ Q _
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun i => by
    change m i ≤ 2 * m i + 1
    omega) hm
  constructor
  · intro R M hc
    exact Limit.of_law (L := L) (H := fun i ω => rankedProfile t (R i ω, M i ω))
      (G := fun i ω => Limit.board (L i) (N ω) (B ω) t)
      (fun i => Limit.clocks_ident h (ha i) t (hc i).1 (hc i).2.1 (hc i).2.2)
      (Limit.poisson h hL ha t)
  · intro j hj X G hr
    exact Limit.of_law (L := L) (H := fun i ω => dropProfile (X i ω) (G i ω))
      (G := fun i ω => Limit.exactBoard (L i) (N ω) (B ω) (j i))
      (fun i => Limit.fixed_ident h (j i) (hr i))
      (Limit.deterministic h hL ha j hj)

end TetrominoDeposition.FiniteRing
