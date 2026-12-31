/-
Le Chen. The straight and pinned maxima use the same suffix kernel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PieceOrder
public import TetrominoDeposition.Ages.PinnedInputDef
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T r z γ M L θ cap H k K B P : ℝ} {N : ℕ} {x y : ℤ} {ω : Ω}

lemma piece_output (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hz : 0 ≤ z) (hT : 0 ≤ T) (u : ℝ) (N : ℕ) :
    OutputOn (X.pieceKernel z T u ω) (fun _ => 0) (fun i => X.score z T u i ω) N ∧
    OutputOn (X.pieceKernel z T u ω) (fun i => X.pinScore u z i ω)
      (fun i => X.score 0 (z+T) u i ω - X.score 0 z u 0 ω) N := by
  constructor
  · intro i _
    obtain ⟨j,hj⟩ := score_winner hn hd z T u i
    exact ⟨fun _ _ h => by rw [zero_add]; exact HasScore.le_score h hn hd,
      j,_,hj,(zero_add _).symm⟩
  intro i _
  obtain ⟨j,q,hj,he⟩ := score_cut hn hd le_rfl hz hT u i
  rw [zero_add] at hj
  refine ⟨?_,j,q,hj,?_⟩
  · intro k p hp
    have hp' : X.HasScore (0+z) T u k i ω p := by rw [zero_add]; exact hp
    unfold pinScore
    linarith only [hp'.prepend hn hd le_rfl hz hT]
  unfold pinScore
  linarith only [he]

end Diagram

end TetrominoDeposition.Ages
