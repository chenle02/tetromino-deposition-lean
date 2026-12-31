/-
Le Chen. One matching time for each sufficiently large circumference. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalMatch.Growth

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Ring.Matching

/-- Clipping the requested level at B(t₀) gives a total function of L.
At equality the clipped level is already the desired square root. -/
lemma select_times {B : ℝ → ℝ} {t₀ : ℝ} (hc : ContinuousOn B (Ici t₀))
    (hg : Tendsto B atTop atTop) (hm : MonotoneOn B (Ici t₀)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      ∀ L : ℕ, (B t₀)^2 ≤ (L:ℝ) → t₀ ≤ T L ∧ B (T L) = Real.sqrt (L:ℝ) := by
  have level (L : ℕ) : ∃ t ∈ Ici t₀, B t = max (B t₀) (Real.sqrt (L:ℝ)) :=
    intermediate_value_Ici hc hg (le_max_left _ _)
  choose T ht hb using level
  refine ⟨T,times_atTop hm ht (fun L => (le_max_right _ _).trans_eq (hb L).symm),?_⟩
  intro L hL
  exact ⟨ht L,(hb L).trans (max_eq_right (Real.le_sqrt_of_sq_le hL))⟩

end TetrominoDeposition.Ring.Matching
