/-
Le Chen. T:sh-order, I11b. Displacement from a bin anchor. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Shells.Free.BridgeScale
public import TetrominoDeposition.Shells.Free.Full
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.A2

open Shells Shells.Variables

lemma far {S : Scales} {s : ℝ} {z i j y : ℤ} (hy : y ∈ Free.bin S s z j) :
    (S.B s)^2 * (|(i:ℝ)-j|-1) ≤ |(y:ℝ) - (Free.anchor S s z i:ℝ)| := by
  have h := Free.anchor_distance S s z i j
  rw [Int.cast_sub] at h
  have h' := Free.bridge_displacement hy
  rw [abs_sub_comm] at h'
  have hd := (h.trans (abs_sub_le _ (y:ℝ) _)).trans (add_le_add h' le_rfl)
  change S.W s * (|(i:ℝ)-j|-1) ≤ _
  linarith only [hd]

end TetrominoDeposition.Sh.Upright.A2
