/-
Le Chen. Translating ordinary panels with the same launches. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells

open Cell (AxisZ)
open Diameter (panel)

/-- Both cuts use the before layer, hence the launch window is [a,a+t).
Swapping the axes and the two origins gives the converse. -/
def PanelShift : Prop :=
  ∀ (X Y : AxisZ) (a a₂ t : ℝ), 0 ≤ t →
    (∀ s ∈ Ico 0 t, ∀ z, Launch X (a+s) z ↔ Launch Y (a₂+s) z) →
    ∀ p, panel a t X p → ∃ q, panel a₂ t Y q ∧
      q.start = p.start ∧ q.finish = p.finish ∧ q.word = p.word ∧
      q.reward = p.reward ∧ q.duration = p.duration

end TetrominoDeposition.Shells
