/-
Le Chen. The cost on a line follows the prescribed cost. Book, Chapter 16 (E:tt-track,
E:tt-group).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace TetrominoDeposition.Shells.Lines

/-- E:tt-track. Level one saves at most 2R₁b and is used at or below the target. Level
two saves between 10R₁b and 2R₂b and is used above it. -/
theorem track {U T : ℕ → ℝ} {R₁ R₂ b : ℝ} {K : ℕ} (hR : 0 ≤ R₁) (hR₂ : 20*R₁ ≤ R₂)
    (hb : 0 ≤ b) (h₀ : U 0 = T 0)
    (hT : ∀ j < K, 3*R₁*b ≤ T j-T (j+1) ∧ T j-T (j+1) ≤ 5*R₁*b)
    (h₁ : ∀ j < K, U j ≤ T j → -(2*R₁*b) ≤ U (j+1)-U j ∧ U (j+1)-U j ≤ 0)
    (h₂ : ∀ j < K, T j < U j → -(2*R₂*b) ≤ U (j+1)-U j ∧ U (j+1)-U j ≤ -(10*R₁*b)) :
    ∀ j ≤ K, |U j-T j| ≤ 3*R₂*b := by
  have e₁ : 0 ≤ R₁*b := mul_nonneg hR hb
  have e₂ : 20*(R₁*b) ≤ R₂*b := by
    have := mul_le_mul_of_nonneg_right hR₂ hb
    linarith only [this]
  intro j
  induction j with
  | zero => intro _; rw [h₀,sub_self,abs_zero]; linarith only [e₁,e₂]
  | succ j ih =>
    intro hj
    obtain ⟨a₁,a₂⟩ := abs_le.mp (ih (by omega))
    obtain ⟨t₁,t₂⟩ := hT j (by omega)
    rw [abs_le]
    rcases le_or_gt (U j) (T j) with h | h
    · obtain ⟨u₁,u₂⟩ := h₁ j (by omega) h
      constructor <;> linarith only [a₁,a₂,t₁,t₂,h,u₁,u₂,e₁,e₂]
    · obtain ⟨u₁,u₂⟩ := h₂ j (by omega) h
      constructor <;> linarith only [a₁,a₂,t₁,t₂,h,u₁,u₂,e₁,e₂]

/-- E:tt-group from the tracking: g is the cost of a group in panels a+1 to c, which
with two old connections competes for the cost U c. -/
theorem group {U : ℕ → ℝ} {σ E L g : ℝ} {K a c : ℕ} (hac : a ≤ c) (hc : c ≤ K)
    (h : ∀ j ≤ K, |U j-σ*j| ≤ E) (hg : U c ≤ U a+g+2*L) :
    σ*((c:ℝ)-a)-2*E-2*L ≤ g := by
  have h₁ := abs_le.mp (h a (hac.trans hc))
  have h₂ := abs_le.mp (h c hc)
  linarith only [h₁.2,h₂.1,hg]

end TetrominoDeposition.Shells.Lines
