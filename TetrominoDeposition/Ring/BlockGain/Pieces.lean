/-
Le Chen. A block split at its cuts: the window pieces of the C_{2L} word and of the doubled
C_L word, and the hybrid word. Book, Chapter 17 (outer intervals of duration T around the
middle of length r).
-/
module

public import TetrominoDeposition.Ring.BlockGain.Window

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.BlockGain

open Graphical Lift ArcGain

variable {M : ℕ} [NeZero M] {n : Counts}

/-- The window (s, s'] of the chronological word, in drop form. -/
def piece (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (s s' : Time) : List (Letter M) :=
  (word M n b s').drop (total (sites M n) s)

lemma total_mono (hn : regular n) {s s' : Time} (h : s ≤ s') :
    total (sites M n) s ≤ total (sites M n) s' :=
  Finset.sum_le_sum fun i _ => (hn i.val).2.1 h

/-- The word up to s is the prefix of the word up to a later time. -/
lemma word_take (hn : regular n) (b : Cell.Bits) {s s' : Time} (h : s ≤ s') :
    (word M n b s').take (total (sites M n) s) = word M n b s := by
  unfold word
  rw [← List.map_take, List.take_range, Nat.min_eq_left (total_mono hn h)]

lemma word_split (hn : regular n) (b : Cell.Bits) {s s' : Time} (h : s ≤ s') :
    word M n b s' = word M n b s ++ piece M n b s s' := by
  rw [piece, ← word_take hn b h, List.take_append_drop]

/-- Consecutive windows concatenate. -/
lemma piece_append (hn : regular n) (b : Cell.Bits) {s s' s'' : Time} (h : s ≤ s')
    (h' : s' ≤ s'') :
    piece M n b s s'' = piece M n b s s' ++ piece M n b s' s'' := by
  conv_lhs => rw [piece, word_split hn b h']
  rw [List.drop_append_of_le_length]
  · rfl
  · simp [word, total_mono hn h]

/-- A window is the word of the record restarted at its start. -/
lemma piece_restart (hn : regular n) (b : Cell.Bits) {s s' : Time} (h : s ≤ s') :
    piece M n b s s' = word M (shiftCounts s n) (shiftBits s n b) (s' - s) := by
  rw [piece, ← window_word hn b s (s' - s), add_tsub_cancel_of_le h]

/-- The three pieces of a block at the cuts s₀ ≤ s₁ ≤ s₂ ≤ s₃. -/
lemma block_pieces (hn : regular n) (b : Cell.Bits) {s₀ s₁ s₂ s₃ : Time}
    (h₁ : s₀ ≤ s₁) (h₂ : s₁ ≤ s₂) (h₃ : s₂ ≤ s₃) :
    piece M n b s₀ s₃ = piece M n b s₀ s₁ ++ piece M n b s₁ s₂ ++ piece M n b s₂ s₃ := by
  rw [piece_append hn b (h₁.trans h₂) h₃, piece_append hn b h₁ h₂]

lemma doubled_append {L : ℕ} (u w : List (Letter L)) :
    doubled (u ++ w) = doubled u ++ doubled w := by
  simp [doubled, List.flatMap_append]

/-- The doubled C_L block at the same cuts. -/
lemma doubled_pieces {L : ℕ} [NeZero L] (hn : regular n) (b : Cell.Bits)
    {s₀ s₁ s₂ s₃ : Time} (h₁ : s₀ ≤ s₁) (h₂ : s₁ ≤ s₂) (h₃ : s₂ ≤ s₃) :
    doubled (piece L n b s₀ s₃) = doubled (piece L n b s₀ s₁) ++
      doubled (piece L n b s₁ s₂) ++ doubled (piece L n b s₂ s₃) := by
  rw [block_pieces hn b h₁ h₂ h₃, doubled_append, doubled_append]

/-- The hybrid word: duplicated outer pieces, independent middle. -/
def hybrid (L : ℕ) [NeZero L] (n : Counts) (b : Cell.Bits) (s₀ s₁ s₂ s₃ : Time) :
    List (Letter (2*L)) :=
  doubled (piece L n b s₀ s₁) ++ piece (2*L) n b s₁ s₂ ++ doubled (piece L n b s₂ s₃)

end TetrominoDeposition.Ring.BlockGain
