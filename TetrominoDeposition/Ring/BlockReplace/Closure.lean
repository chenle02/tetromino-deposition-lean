/-
Le Chen. Replacing a single block in a ring word. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockReplace.Gap

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Ring

open BlockReplace

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Both versions of the middle block use the same outside comparison.
The unprimed gap and the shortfall bound also hold when the two versions
coincide. -/
theorem blockReplace.{u} : BlockReplace.{u} := by
  intro L _ z c
  refine ⟨proxy_meas z c,?_,?_⟩
  · intro a w u hw hu
    exact ⟨gap_bound z c a hw hu,fun _ hd => drop_bound z a hw hu hd⟩
  · intro Ω _ P _ a w w' u M ma mw mw' mu ha hw hw' hu ia iu
      R D hr hR hd hD hd' hD' F Q
    obtain ⟨hf,hF⟩ := gap_fourth z c ma mw mu hw hu hr hR hd hD
    obtain ⟨hf',hF'⟩ := gap_fourth z c ma mw' mu hw' hu hr hR hd' hD'
    exact ⟨proxy_integrable z c ma mu ha hu ia iu,hf,hF,replace_fourth hf hF hf' hF'⟩

end TetrominoDeposition.Ring
