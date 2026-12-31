/-
Le Chen. The age projections, two marginals and the covariance identity. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleAgesCovariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Triple.Physical

theorem tripleAges.{u} : TripleAges.{u} := by
  intro Ω _ P _ data ν _ row a ρ _ M _ F _ κ hl h
  have hm := middle_law hl (row := row) (M := M) (h.mono fun _ hn => ⟨hn.1, hn.2.2.1⟩)
  have hf := fresh_law hm (a := a) (ρ := ρ) (F := F)
    (h.mono fun _ hn => ⟨hn.2.1, hn.2.2.2⟩)
  refine ⟨?_, ages hm hf, ?_, age_cov hm⟩
  · intro m
    unfold κ Triple.ageLaw
    infer_instance
  · filter_upwards [h, hm, hf] with n h hm hf
    exact ⟨walk_marginal hm, fresh_product h.2.1 hf⟩

end TetrominoDeposition.Endgame
