/-
Le Chen. No sequence of hits can have nearly linear stationary profiles. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapFlatDeficit
public import TetrominoDeposition.Ages.GapPenalty
public import TetrominoDeposition.Ages.GapNonzero
public import TetrominoDeposition.Ages.GapTooFew
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include Y G in
lemma impossible : False := by
  obtain ⟨β,hb,hs⟩ := Y.nonzero G (fun _ he _ hd => Y.gain_lower G he hd) (Y.flat_negative G)
  have hp := Y.penalty G hb hs
  exact Y.too_few G hb (by norm_num : (0:ℝ) < 1/16) hp (Y.flat_deficit G hb hp)

end GapRow

end Diagram

end TetrominoDeposition.Ages
