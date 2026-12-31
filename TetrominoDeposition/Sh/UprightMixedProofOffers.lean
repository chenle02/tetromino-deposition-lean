/-
Le Chen. T:sh-order, I15b. All offers and lengths. Book, Chapter 20. Adapted from
Gaussian.MixedTransferClosure.AllOffers and Sizes. I2 supplies the pin and the zero slope.
-/
module

public import TetrominoDeposition.Sh.UprightMixedProofCompare

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Sh.UprightTransfer

open Graphical Gaussian Gaussian.Transfer

universe u

/-- Removing the normalization adds a multiple of a centred coordinate.
That multiple is integrable for each particular test. -/
lemma restore_offers {σ : Law} {δ C : ℝ} (hσ : Upright.Equilibrium.Attains.{u} 0 σ) (hc : 0 < C)
    (h : ∀ m : ℕ, 1 ≤ m → ∀ a : Test m,
      Integrable a.prod σ ∧ |∫ X, a.prod X ∂σ| ≤ C * (m : ℝ) ^ (1-δ)) :
    Mixed σ δ := by
  refine ⟨C, hc, ?_⟩
  intro m k hk hkm I hI sub f
  let r := I.sup' hI f
  let a : Test m := ⟨k, hk, hkm, I, hI, sub, fun i => f i - r,
    (sup_shift hI f r).trans (sub_self r)⟩
  obtain ⟨ha, hbound⟩ := h m (hk.trans hkm) a
  have shift (X : Profile ℝ) :
      offered I hI a.f X = offered I hI f X - r := by
    unfold offered
    change (I.sup' hI fun i => X i + (f i - r)) = _
    simp only [← add_sub_assoc]
    exact sup_shift hI (fun i => X i + f i) r
  have heq : (fun X : Profile ℝ => X k * offered I hI f X) =ᵐ[σ]
      (fun X => a.prod X + X k * r) := by
    filter_upwards [hσ.2.1] with X hX
    change X k * _ = (offered I hI a.f X - X 0) * (X k - X 0) + X k * r
    rw [shift X, hX]
    ring
  have hi := hσ.2.2.2.1 (k : ℤ)
  have hz := centred hσ (k : ℤ)
  have hc' := hi.mul_const r
  refine ⟨(ha.add hc').congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add ha hc', integral_mul_const, hz, zero_mul, add_zero]
  exact hbound

lemma all_lengths {σ : Law} [IsProbabilityMeasure σ] {K C δ : ℝ}
    (hp : Upright.Equilibrium.Attains.{u} 0 σ) (hK : 0 < K) (hC : 0 < C) (hd : 0 < δ)
    (hs : ∀ m : ℕ, 1 ≤ m → Fourth σ id m K)
    (hlarge : ∀ᶠ m : ℕ in atTop, ∀ a : Test m,
      |∫ Y, a.prod Y ∂σ| ≤ C * (m : ℝ) ^ (1-δ)) :
    Mixed σ δ := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hlarge
  let C₀ := (1+K*(M : ℝ)) * (M : ℝ)^δ
  apply restore_offers (C := max C C₀) hp (hC.trans_le (le_max_left _ _))
  intro m hm a
  refine ⟨a.integrable (hs m hm), ?_⟩
  rcases le_total M m with h|h
  · exact (hM m h a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have h' : (m : ℝ) ≤ M := by exact_mod_cast h
    exact ((a.small (hs m hm)).trans (finite_range hm' h' hK hd)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end TetrominoDeposition.Sh.UprightTransfer
