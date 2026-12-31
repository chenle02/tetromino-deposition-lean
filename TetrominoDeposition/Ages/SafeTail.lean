/-
Le Chen. Induction on the remaining number of grid points. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RestartStop
public import TetrominoDeposition.Ages.GuardPenalty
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

variable {r u l ξ B ε : ℝ}

lemma safe_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : X.GridBound u r l ξ B ε) (hc : ε * Real.exp 7 * crossSum 1 ≤ 1)
    (hl : 0 < l) (hB : 0 < B) {e : ℝ} {G : Finset ℝ} {F : Finset ℤ}
    (hG : ∀ p ∈ G, p ∈ Icc 0 e)
    (hr : ∀ p ∈ G, p ≤ r) (h₀ : 0 ∈ G)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) (z : ℝ) :
    X.law.real (X.safeExcess e u l ξ B z G F) ≤ Real.exp 6 * Real.exp (-z) := by
  rcases le_or_gt z 6 with hz | hz
  · exact X.trivial_exp_bound hz _
  let S := fun (p : G) (j : ℤ) => X.safeExcess (e-p) u l ξ B (z-7+|(j:ℝ)|/2)
    (gridTail G p) (shiftBox F (B/l) (ξ*p) j)
  have hs (p : G) (i : ℤ) : X.Reads (X.past (e-p)) (S p i) :=
    safeExcess_reads h hk (gridTail_bounds hG p) _ _ _ _ _ _
  refine restart_stop h (firstCross_reads h hk hG u l ξ B F) hs ?_ ?_
    (hg e G hG hr F hF) hc
  · filter_upwards [hk.1] with ω hω
    exact safeExcess_split hω.1 hω.2 hl hB hz hG h₀ hF
  intro p hp i
  have hr' (s) (hs : s ∈ gridTail G p) : s ≤ r := by
    have ht := hr _ (mem_gridTail.mp hs).2
    linarith only [ht,hp]
  exact safe_tail h hk hg hc hl hB (gridTail_bounds hG p)
    hr' (zero_mem_gridTail.mpr p.property) (shiftBox_diameter F (B/l) (ξ*p) i) (z-7+|(i:ℝ)|/2)
termination_by G.card
decreasing_by exact gridTail_card_lt h₀ hp

end Diagram

end TetrominoDeposition.Ages
