/-
Le Chen. A measurable function of a restricted record and its bonds. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalBonds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

abbrev WindowRecord := (Counts × Bits) × Profile ℝ

def pathReader (s : Time) (y : ℤ) (r : ℝ) (w : WindowRecord) :=
  readValue .path s y r w.1.1 w.1.2 (fromBonds y w.2)

lemma pathReader_meas (s : Time) (y : ℤ) (r : ℝ) : Measurable (pathReader s y r) :=
  read_meas measurable_fst.fst measurable_fst.snd ((fromBonds_meas y).comp measurable_snd)
    .path s y r

/-- No agreement condition on any count, mark or bond outside the window.
The deterministic time centering can be subtracted after reading. -/
lemma pathReader_eq (hn : good n) (hr : 0 ≤ r) (w : WindowRecord)
    (he : ∀ i, distance i y ≤ r → n i = w.1.1 i ∧ ∀ j, b (i,j) = w.1.2 (i,j))
    (hb : bondsOn r y w.2 X) :
    pathReader s y r w = limited .path y r n b s X - X y :=
  read_local hn hr he fun _ h => fromBonds_eq hr hb h

end TetrominoDeposition.Endgame
