/-
Le Chen. Extending the slope interval and controlling one more tracking step. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.LongBandVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem safeVelocityStep : SafeVelocityStep := by
  intro v hv hf V g b l X h θ r hV hg hc hs hb hb' hl hX hh hh' hθ hu hr hr' hd
  obtain ⟨m,hm,hmin⟩ := buffered_minimum hv hV hg hc hs hl hX
  rcases le_total r (sSup (nearSlopes v V l X h)-sInf (nearSlopes v V l X h)) with he|he
  · exact long_tests hv (by linarith : 0 < V) hl hX hh hθ hu hr he
  exact short_tests hv hf hV hb hb' hl hX hh hh' hθ hu hr hr' hd hm hmin he

theorem exitStep : ExitStep :=
  ⟨extendSlopes,safeVelocityStep⟩

end TetrominoDeposition.Cell
