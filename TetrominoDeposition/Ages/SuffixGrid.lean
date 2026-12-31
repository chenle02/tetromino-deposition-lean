/-
Le Chen. Nested finite tests of suffix duration, including both endpoints. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SuffixPersistence

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

def suffixRat (k : ℕ) : ℝ := ((exists_surjective_nat ℚ).choose k : ℚ)

def suffixGrid (r : ℝ) (n : ℕ) : Finset ℝ :=
  insert 0 (insert r (((Finset.range n).image suffixRat).filter fun p => p ∈ Icc 0 r))

variable {r p : ℝ} {n : ℕ}

lemma mem_suffixGrid : p ∈ suffixGrid r n ↔
    p = 0 ∨ p = r ∨ ((∃ k < n, suffixRat k = p) ∧ p ∈ Icc 0 r) := by
  simp only [suffixGrid,Finset.mem_insert,Finset.mem_filter,Finset.mem_image,Finset.mem_range]

lemma zero_mem_suffixGrid (r : ℝ) (n : ℕ) : 0 ∈ suffixGrid r n :=
  mem_suffixGrid.mpr (.inl rfl)

lemma end_mem_suffixGrid (r : ℝ) (n : ℕ) : r ∈ suffixGrid r n :=
  mem_suffixGrid.mpr (.inr (.inl rfl))

lemma suffixGrid_bounds (hr : 0 ≤ r) (hp : p ∈ suffixGrid r n) : p ∈ Icc 0 r := by
  rcases mem_suffixGrid.mp hp with rfl | rfl | ⟨_,h⟩
  · exact ⟨le_rfl,hr⟩
  · exact ⟨hr,le_rfl⟩
  · exact h

lemma suffixGrid_mono (r : ℝ) : Monotone (suffixGrid r) := by
  intro m n hmn p hp
  rw [mem_suffixGrid] at hp ⊢
  exact hp.imp_right fun h => h.imp_right fun ⟨⟨k,hk,he⟩,ht⟩ =>
    ⟨⟨k,hk.trans_le hmn,he⟩,ht⟩

lemma rational_mem_suffixGrid {t : ℚ} (ht : (t : ℝ) ∈ Icc 0 r) :
    ∃ n, (t : ℝ) ∈ suffixGrid r n := by
  obtain ⟨k,hk⟩ := (exists_surjective_nat ℚ).choose_spec t
  refine ⟨k+1,mem_suffixGrid.mpr (.inr (.inr ⟨⟨k,Nat.lt_succ_self k,?_⟩,ht⟩))⟩
  rw [suffixRat,hk]

lemma suffixGrid_iff (hr : 0 ≤ r) {P : ℝ → Prop}
    (h : ∀ p ∈ Icc 0 r, P p → ∃ t : ℚ, (t : ℝ) ∈ Icc 0 p ∧ P t) :
    (∃ p ∈ Icc 0 r, P p) ↔ ∃ n, ∃ p ∈ suffixGrid r n, P p := by
  constructor
  · rintro ⟨p,hp,hP⟩
    obtain ⟨t,ht,hQ⟩ := h p hp hP
    obtain ⟨n,hn⟩ := rational_mem_suffixGrid (r := r) (t := t) ⟨ht.1,ht.2.trans hp.2⟩
    exact ⟨n,t,hn,hQ⟩
  · rintro ⟨n,p,hp,hP⟩
    exact ⟨p,suffixGrid_bounds hr hp,hP⟩

end TetrominoDeposition.Ages.Diagram
