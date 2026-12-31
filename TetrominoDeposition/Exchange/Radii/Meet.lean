/-
Le Chen. The failures of P:tt-many over the list of radii: smaller slacks keep the
meetings, and the count over the list is the count over the dyadic radii. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Exchange.Radii.Shell

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Variables

/-- Smaller slacks leave fewer paths, so the meetings and the separation stay. -/
theorem meets_mono {s : System} {r W b D₀ ξ ξ' w a a' : ℝ} (hb : 0 ≤ b) (h1 : a ≤ ξ)
    (h2 : a' ≤ ξ') (H : s.MeetsMany r W b D₀ ξ ξ' w) : s.MeetsMany r W b D₀ a a' w := by
  have key : ∀ {x y : ℝ} {J : Bool} {T K : ℝ} {p : History}, x ≤ y →
      s.Tame J (x*b) T K p → s.Tame J (y*b) T K p := by
    rintro x y J T K p hxy ⟨c, c1, c2, c3⟩
    exact ⟨c, c1, by linarith [mul_le_mul_of_nonneg_right hxy hb], c3⟩
  exact fun J p q => ⟨fun hp hq => (H J p q).1 (key h1 hp) (key h1 hq),
    fun hp hq => (H J p q).2 (key h2 hp) (key h2 hq)⟩

/-- The radii of the list are the dyadic radii of X07 and X08. -/
lemma level_mem {ρ n : ℝ} (i : Fin (Ordered.dyadicCount n ρ)) :
    level ρ n i ∈ indices (1-ρ/2) (1-ρ/4) n := by
  have h : i.rev.val < ⌊(1-ρ/4) * Real.log n / Real.log 2⌋₊ + 1 -
    ⌈(1-ρ/2) * Real.log n / Real.log 2⌉₊ := i.rev.isLt
  refine Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, ?_⟩
  unfold level
  omega

lemma indices_card (ρ n : ℝ) :
    (indices (1-ρ/2) (1-ρ/4) n).card = Ordered.dyadicCount n ρ := by
  simp [indices, Ordered.dyadicCount]

open scoped Classical in
/-- The number of failures over the list. -/
lemma failures_card {Ω : Type*} (E : ℕ → Set Ω) (ρ n : ℝ) (x : Ω) :
    Ordered.failures (fun i : Fin (Ordered.dyadicCount n ρ) => E (level ρ n i)) x =
      ((indices (1-ρ/2) (1-ρ/4) n).filter fun j => x ∈ E j).card := by
  rw [Finset.card_filter, indices, Finset.sum_Ico_eq_sum_range, Finset.sum_range,
    ← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun i _ => rfl

end TetrominoDeposition.Exchange.Radii
