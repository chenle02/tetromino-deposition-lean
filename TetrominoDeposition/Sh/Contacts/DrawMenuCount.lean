/-
Le Chen. Count possible levels and offsets at one switch. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.WeightedDraw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts.DrawMenu

/-- The centre can be anywhere within D steps of the switch, endpoints included. -/
lemma offset {i z : ℤ} {D : ℕ} (h : |z-i| ≤ (D : ℤ)) :
    ∃ d : Fin (2*D+1), i + d.val - (D : ℤ) = z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  refine ⟨⟨(z-i+D).toNat, by omega⟩, ?_⟩
  change i + ((z-i+D).toNat : ℤ) - (D : ℤ) = z
  omega

/-- Sum a gated charge over all switch positions, levels and offsets.
Only one switch position can have a nonempty gate on this record. -/
lemma count {β : Type*} (K D : ℕ) (G : ℤ → Set β) (g : β → ℝ≥0∞) (x : β)
    (hu : ∀ i j, x ∈ G i → x ∈ G j → i = j) :
    (∑' q : ℤ × Fin K × Fin (2*D+1), (G q.1).indicator g x) ≤
      ((K : ℝ≥0∞) * ((2*D+1 : ℕ) : ℝ≥0∞)) * g x := by
  rw [tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  by_cases he : ∃ i, x ∈ G i
  · obtain ⟨i,hi⟩ := he
    rw [tsum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j hj
      have h : x ∉ G j := fun h => hj (hu j i h hi)
      rw [indicator_of_notMem h, mul_zero]
  · have hz : ∀ i, (G i).indicator g x = 0 :=
      fun i => indicator_of_notMem (fun hi => he ⟨i,hi⟩) _
    simp only [hz, mul_zero, tsum_zero]
    exact bot_le

end TetrominoDeposition.Sh.Contacts.DrawMenu
