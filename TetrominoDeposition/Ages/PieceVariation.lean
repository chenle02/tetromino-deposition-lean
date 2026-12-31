/-
Le Chen. The common start charge on a successful trial. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PieceOutput
public import TetrominoDeposition.Ages.CenterCharge
public import TetrominoDeposition.Ages.Reversal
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

lemma piece_variation {i j : ℤ} (h : LineInput.{v}) (hn : good (X.N ω))
    (hd : Cell.exactDepth (X.N ω)) (hz : 0 ≤ z) (hT : 0 ≤ T) (hN : 1 ≤ N)
    (hji : j ≤ i) (hi : ω ∈ X.success z T u B i 0) (hj : ω ∈ X.success z T u B j N) :
    X.centerCharge u T z N ω ≤ 8*B - 2*X.pinScore u z j ω := by
  obtain ⟨p,hp,hp'⟩ := hi
  obtain ⟨q,hq,hq'⟩ := hj
  obtain ⟨a,b,ha,hb,hab⟩ := exchange_slab h hn (show (0:ℤ) < N by omega) hji hp hq
  let d := 2*B+X.excessScore u T z 0 ω+X.excessScore u T z N ω
  have hex (x : ℤ) : X.score z T u x ω - T*X.speed u ≤ X.excessScore u T z x ω :=
    le_max_left _ _
  have h₀ : X.score z T u 0 ω - a ≤ d := by
    unfold d
    linarith only [hp',hq',hab,hb.le_score hn hd,hex 0,hex N]
  have h₁ : X.score z T u N ω - q ≤ d := by
    unfold d
    linarith only [hp',hq',hp.le_score hn hd,hex 0,hex N]
  obtain ⟨hF,hS⟩ := piece_output hn hd hz hT u N
  have hv := common_start_variation (piece_ordered h hn z T u) hF hS
    (x := j) (d := d) ⟨a,ha,h₀⟩ ⟨q,hq,h₁⟩
  rw [Nat.cast_zero] at hv
  change X.changedVariation u T z N ω ≤ X.changedScore u T z 0 ω +
    X.changedScore u T z N ω - 2*X.pinScore u z j ω + 4*d at hv
  unfold centerCharge badCharge
  unfold d at hv
  linarith only [hv]

end Diagram

end TetrominoDeposition.Ages
