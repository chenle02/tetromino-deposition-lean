/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Parameters.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Search

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

lemma choose_k {δ : ℝ} (hδ : 0 < δ) (MpP M : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ MpP + M - k*δ < -M := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((MpP+2*M)/δ))
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  exact ⟨k,by exact_mod_cast hk₁.le,by linarith [(div_lt_iff₀ hδ).mp hk₂]⟩

lemma choose_radius {eps : ℝ} (hc : 0 < 1/4 - 2*eps) (MpP M Mp : ℝ) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ MpP + M + k*Mp - (1/4-2*eps)*A < -M := by
  obtain ⟨A,hA⟩ := exists_gt (max 1 ((MpP+2*M+k*Mp)/(1/4-2*eps)))
  obtain ⟨hA₁,hA₂⟩ := max_lt_iff.mp hA
  exact ⟨A,hA₁.le,by linarith [(div_lt_iff₀ hc).mp hA₂]⟩

lemma choose_groups {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (k : ℕ) :
    ∃ L : ℕ, (1-(p/2)^k)^L ≤ 1/10 := by
  have h₀ : 0 ≤ 1 - (p/2)^k :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) (by linarith))
  have h₁ : 1 - (p/2)^k < 1 := sub_lt_self _ (by positivity)
  obtain ⟨L,hL⟩ := ((tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁)).2
    (1/10:ℝ) (by norm_num)).exists
  exact ⟨L,hL.le⟩

end TetrominoDeposition.Sh.Upright.Inverse.Search
