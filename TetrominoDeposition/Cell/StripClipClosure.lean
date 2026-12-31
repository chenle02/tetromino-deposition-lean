/-
Le Chen. Centring and translation for the clipped score. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripClipSlide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripClip

theorem stripClip : StripClip := by
  intro α ρ _ hc t s h l hs B Φ hB hΦ C a μ
  obtain ⟨Z,hz,he,h0⟩ := version hc t s h l hs B Φ hB hΦ
  refine ⟨Z,hz,he,?_⟩
  intro v W L hv _hw X Y U V
  exact ⟨centered hc a l v W L hz (he.mono fun _ h => h.2) h0,
    average_eq hc a l v W L (he.mono fun _ h => h.1),
    average_refresh a l v hv W L Z⟩

end TetrominoDeposition.Cell
