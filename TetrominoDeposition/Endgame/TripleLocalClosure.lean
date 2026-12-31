/-
Le Chen. From LocalBounds to the gains and whole-path cuts for the two triples. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.TripleLocalCuts

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Triple.Physical

theorem tripleLocal.{u} : TripleLocal.{u} := by
  intro b ε he hb Ω _ P _ data ν _ row M _ F _ Λ _ r ω ω' hd hl h
  subst b
  have hm := middle_law hl (row := row) (M := M) (h.mono fun _ hn => ⟨hn.1, hn.2.1⟩)
  have hf := far_law he hb hl hm (Λ := Λ) (h.mono fun _ hn => hn.2.2.1)
  exact ⟨gains (Doubling.radius data.B ε) hl hm (F := F) (h.mono fun _ hn => hn.2.2.2),
    cuts he hb hl hm hf⟩

end TetrominoDeposition.Endgame
