/-
Le Chen. Length and coverage of the descending sweeps. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.ResetTarget
public import TetrominoDeposition.Ring.Dynamics

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ}

lemma sweep_length (g : Mark) (a : ZMod L) (n : ℕ) : (sweep g a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [sweep, List.length_append, List.length_singleton, ih]

lemma sweep_mem {g : Mark} {a : ZMod L} {n : ℕ} {b : Letter L} :
    b ∈ sweep g a n ↔ ∃ i : ℕ, i < n ∧ b = (a + (i : ZMod L), g) := by
  induction n generalizing a with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep, List.mem_append, List.mem_singleton, ih]
    have hc (i : ℕ) : a + (i.succ : ZMod L) = a + 1 + (i : ZMod L) := by
      rw [Nat.cast_succ, add_comm (i : ZMod L) 1, add_assoc]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i.succ, Nat.succ_lt_succ hi, by rw [hc, h]⟩
      · exact ⟨0, Nat.succ_pos _, by simpa only [Nat.cast_zero, add_zero] using h⟩
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inr (by simpa only [Nat.cast_zero, add_zero] using h)
      | succ i => exact Or.inl ⟨i, Nat.lt_of_succ_lt_succ hi, by rwa [hc] at h⟩

lemma sweep_fits {g : Mark} (hw : Landing.width g < L) (a : ZMod L) (n : ℕ) :
    Fits (sweep g a n) := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := sweep_mem.mp hb
  exact hw

lemma sweep_all [NeZero L] (g : Mark) (x : ZMod L) : (x,g) ∈ sweep g 0 L := by
  exact sweep_mem.mpr ⟨x.val, x.val_lt, by rw [zero_add, ZMod.natCast_zmod_val]⟩

lemma sweep_ends [NeZero L] (g : Mark) (x : ZMod L) :
    x = 0 ∨ (x,g) ∈ sweep g 1 (L-1) := by
  have hx := x.val_lt
  cases hv : x.val with
  | zero => exact Or.inl ((ZMod.val_eq_zero x).mp hv)
  | succ i =>
    refine Or.inr (sweep_mem.mpr ⟨i, by omega, ?_⟩)
    rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_succ, add_comm (i : ZMod L) 1]

lemma reset_shape [NeZero L] {g : Mark} (hw : Landing.width g < L) :
    (resetWord L g).length = 2*L ∧ Fits (resetWord L g) := by
  constructor
  · simp only [resetWord, List.length_append, List.length_singleton, sweep_length]
    have hL := NeZero.pos L
    omega
  · intro b hb
    simp only [resetWord, List.mem_append, List.mem_singleton] at hb
    rcases hb with (h | rfl) | h
    · exact sweep_fits hw 0 L b h
    · exact hw
    · exact sweep_fits hw 1 (L-1) b h

end TetrominoDeposition.Ring
