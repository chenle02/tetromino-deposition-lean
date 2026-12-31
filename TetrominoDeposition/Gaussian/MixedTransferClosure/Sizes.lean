/-
Le Chen. From an eventual estimate to every length. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.AllOffers
public import TetrominoDeposition.Gaussian.MixedTransferClosure.Fourth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

/-- On a bounded range use 1 plus the fourth moment. This also covers
positive δ above one, without comparing m^(1-δ) with a constant. -/
lemma finite_range {m M K δ : ℝ} (hm : 1 ≤ m) (hM : m ≤ M)
    (hK : 0 < K) (hd : 0 < δ) :
    1 + K * m^2 ≤ ((1+K*M)*M^δ)*m^(1-δ) := by
  have hm0 := zero_lt_one.trans_le hm
  have hM0 := hm0.trans_le hM
  calc
    _ ≤ (1+K*M)*m := by
      have h := mul_le_mul_of_nonneg_left hM (mul_nonneg hK.le hm0.le)
      nlinarith only [h, hm]
    _ = ((1+K*M)*m^δ)*m^(1-δ) := by
      rw [mul_assoc, ← Real.rpow_add hm0, show δ + (1-δ) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0.le hM hd.le) (by positivity))
      (by positivity)

lemma all_sizes {σ : Law} [IsProbabilityMeasure σ] {K C δ : ℝ}
    (hp : ProfileInput σ) (hK : 0 < K) (hC : 0 < C) (hd : 0 < δ)
    (hs : ∀ m : ℕ, 1 ≤ m → Fourth σ id m K)
    (hlarge : ∀ᶠ m : ℕ in atTop, ∀ a : Test m,
      |∫ Y, a.prod Y ∂σ| ≤ C * (m : ℝ) ^ (1-δ)) :
    Mixed σ δ := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hlarge
  let C₀ := (1+K*(M : ℝ)) * (M : ℝ)^δ
  apply mixed_of_normalized (C := max C C₀) hp (hC.trans_le (le_max_left _ _))
  intro m hm a
  refine ⟨a.integrable (hs m hm), ?_⟩
  rcases le_total M m with h|h
  · exact (hM m h a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have h' : (m : ℝ) ≤ M := by exact_mod_cast h
    exact ((a.small (hs m hm)).trans (finite_range hm' h' hK hd)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end TetrominoDeposition.Gaussian.Transfer
