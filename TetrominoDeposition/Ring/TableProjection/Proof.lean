/-
Le Chen. Projection to the scale table, row 8B-P. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.TableProjection.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

/-- The Poisson table supplies both rows of the scale table directly. -/
theorem tableProjection.{u} : TableProjection.{u} := by
  intro L _ Ω _ P H B T t k K h
  obtain ⟨stats, _, _, _, _, early, late⟩ := h
  refine ⟨stats.2.2.2.2.1, stats.2.2.1 0, stats.2.2.2.1, ?_, ?_⟩
  · intro ht
    obtain ⟨d, v, m, _⟩ := early ht
    exact ⟨d, v, m⟩
  · intro ht
    obtain ⟨d, v, m, _⟩ := late ht
    exact ⟨d, v, m⟩

end TetrominoDeposition.Ring
