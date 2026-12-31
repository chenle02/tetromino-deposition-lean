/-
Le Chen. L:small-words, repeated losses and the final launches. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGain.Launch
public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Small

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {g i : Mark} {b : ZMod L}

/-- Use the same pair of anchors on each repetition. -/
lemma pairs (hw : Landing.width g < L) (hb : b ∉ differences L g) (r : ℕ) :
    ∃ v : List (Letter L), v.map Prod.snd = List.replicate (2*r) g ∧
      ∀ f : Surface L, peak (run v f) ≤ peak f + r * (2 * (pieceHeight g : ℝ) - 1) := by
  induction r with
  | zero =>
    refine ⟨[], rfl, fun f => ?_⟩
    simp [run]
  | succ r ih =>
    obtain ⟨v,hm,hh⟩ := ih
    refine ⟨v ++ [(0,g),(b,g)], ?_, fun f => ?_⟩
    · rw [List.map_append, hm, Nat.mul_succ, List.replicate_add]
      rfl
    · rw [run_append, Nat.cast_succ]
      linarith [hh f, Gain.two hw b hb (run v f)]

/-- For any n the loss of 8n+1 pairs pays for the cost of 2n
arbitrary final launches and leaves one unit. -/
lemma slow (hw : Landing.width g < L) (hi : Landing.width i < L)
    (hb : b ∉ differences L g) (n : ℕ) :
    let k := 2 * (8*n+1)
    ∃ v : List (Letter L),
      v.map Prod.snd = List.replicate k g ++ List.replicate (2*n) i ∧
      ∀ (f : Surface L) (x : ZMod L),
        run v f x + 1 ≤ peak f + (k : ℝ) * (pieceHeight g : ℝ) := by
  intro k
  obtain ⟨v,hm,hh⟩ := pairs hw hb (8*n+1)
  let tail : List (Letter L) := List.replicate (2*n) (0,i)
  have ht : Fits tail := by
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    exact hi
  refine ⟨v ++ tail, ?_, ?_⟩
  · rw [List.map_append, hm, List.map_replicate]
  intro f x
  have hc := run_compare ht (run v f) 0 (peak (run v f))
    (by intro y; simpa using le_peak (run v f) y) x
  have he := run_bound ht x
  rw [show tail.length = 2*n from List.length_replicate] at he
  rw [run_append]
  dsimp only [k]
  have hl := hh f
  push_cast at hl he ⊢
  linarith

end TetrominoDeposition.FiniteRing.Small
