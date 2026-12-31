/-
Le Chen. A common list of layers for comparing histories. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadLaunch

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

/-- Two prescribed layers and both sides of every indexed arrival.
Padded arrivals merely add ordinary observation points. -/
abbrev Probe := Bool ⊕ Bool × Occurrence

def probe (a b : Layer) : Probe → AxisZ → Layer
  | .inl false, _ => a
  | .inl true, _ => b
  | .inr (false,j), X => before (j.stamp X)
  | .inr (true,j), X => after (j.stamp X)

lemma probe_read (a b : Layer) (j : Probe) : LayerRead (probe a b j) := by
  rcases j with (_|_)|⟨(_|_),j⟩
  · exact layer_const a
  · exact layer_const b
  · exact layer_before j.stamp_meas
  · exact layer_after j.stamp_meas

lemma probe_isLayer {a b : Layer} (ha : IsLayer none a) (hb : IsLayer none b)
    (j : Probe) (X : AxisZ) : IsLayer none (probe a b j X) := by
  rcases j with (_|_)|⟨(_|_),j⟩
  · exact ha
  · exact hb
  · exact .inl rfl
  · exact .inr (.inl rfl)

lemma probe_launch {X : AxisZ} (hX : RegularAxis X) {t : ℝ} {z : Cell.Tag}
    (h : Launch X t z) (a b : Layer) :
    (∃ j, probe a b j X = before t) ∧ (∃ j, probe a b j X = after t) := by
  obtain ⟨j,_,rfl,_⟩ := occurrence_of_launch hX h
  exact ⟨⟨.inr (false,j),rfl⟩,⟨.inr (true,j),rfl⟩⟩

end TetrominoDeposition.Shells.Diameter
