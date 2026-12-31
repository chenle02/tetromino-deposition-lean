/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsTarget
public import TetrominoDeposition.Cell.StripMaximumLength

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

variable {Ω : Type*} {n K L : ℕ} {E M : Fin n → ℤ → Set Ω} {ω : Ω}

/-- Travel for every ordered choice of one visited index per selected child. -/
def fits (E : Fin n → ℤ → Set Ω) (ω : Ω) (L : ℕ) :=
  ∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f →
    ∀ x : Fin (j+1) → ℤ, (∀ i, ω ∈ E (f i) (x i)) →
      (∑ i : Fin j, (x i.succ - x i.castSucc).natAbs) ≤ L

lemma selected (s : Finset (Fin n))
    (hs : ∀ i ∈ s, ω ∈ stripHit K (E i) (M i))
    (h : fits E ω L) : s.card ≤ markLength M K L ω := by
  cases he : s.card with
  | zero => exact Nat.zero_le _
  | succ j =>
    let f := s.orderEmbOfFin he
    have heach (i : Fin (j+1)) : ∃ k ∈ shifts K, ω ∈ E (f i) k ∧ ω ∈ M (f i) k :=
      hs (f i) (s.orderEmbOfFin_mem he i)
    choose x hx hm using heach
    have hj : j < n := by
      have hc := s.card_le_univ
      rw [Fintype.card_fin, he] at hc
      exact hc
    apply StripMaximum.length_ge hj
    exact ⟨(f,x), ⟨f.strictMono, hx, h j f f.strictMono x fun i => (hm i).1⟩,
      fun i => (hm i).2⟩

end StripHits

end TetrominoDeposition.Cell
