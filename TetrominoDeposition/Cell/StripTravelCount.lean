/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTravelLabels

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripTravel

lemma size {s : Set ℤ} {m : ℕ} (h : ∀ k ∈ s, ∀ l ∈ s, k-l+1 ≤ (m:ℤ)) :
    s.Finite ∧ s.ncard ≤ m := by
  rcases s.eq_empty_or_nonempty with he | hn
  · simp [he]
  obtain ⟨a,ha⟩ := hn
  have hb : BddBelow s := by
    refine ⟨a-m, fun k hk => ?_⟩
    have := h a ha k hk
    omega
  have hi := Int.csInf_mem ⟨a,ha⟩ hb
  let t := Finset.Icc (sInf s) (sInf s + m - 1)
  have hs : s ⊆ (t : Set ℤ) := by
    intro k hk
    refine Finset.mem_Icc.mpr ⟨csInf_le hb hk, ?_⟩
    have := h k hk _ hi
    omega
  refine ⟨t.finite_toSet.subset hs, (Set.ncard_le_ncard hs t.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset, Int.card_Icc]
  omega

lemma count {W : ℕ} {d : ℝ} {Z : Set ℝ} {E : Set ℤ} (hW : 0 < (W:ℝ))
    (hd : ∀ p ∈ Z, ∀ q ∈ Z, |p-q| ≤ d)
    (he : ∀ k ∈ E, ∃ p ∈ Z, p ∈ Ico ((k:ℝ)*W) (((k:ℝ)+1)*W)) :
    E.Finite ∧ E.ncard ≤ stripAllowance W d := by
  apply size
  intro k hk l hl
  obtain ⟨p,hp,hk'⟩ := he k hk
  obtain ⟨q,hq,hl'⟩ := he l hl
  exact span hW hk' hl' (hd p hp q hq)

end StripTravel

end TetrominoDeposition.Cell
