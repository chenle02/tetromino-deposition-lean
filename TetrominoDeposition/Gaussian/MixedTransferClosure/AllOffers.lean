/-
Le Chen. Arbitrary real offers and the zero-mean term. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Offers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian.Transfer

open Graphical Cell

lemma sup_shift {I : Finset ℤ} (hI : I.Nonempty) (f : ℤ → ℝ) (r : ℝ) :
    (I.sup' hI fun i => f i - r) = I.sup' hI f - r := by
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i hi =>
    sub_le_sub (Finset.le_sup' f hi) le_rfl) ?_
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' hI f
  rw [h]
  exact Finset.le_sup' (fun j => f j - r) hi

/-- Removing the normalization adds a multiple of a centred coordinate.
That multiple is integrable for each particular test. -/
lemma mixed_of_normalized {σ : Law} {δ C : ℝ} (hσ : ProfileInput σ) (hc : 0 < C)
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
    filter_upwards [hσ.1] with X hX
    change X k * _ = (offered I hI a.f X - X 0) * (X k - X 0) + X k * r
    rw [shift X, hX]
    ring
  obtain ⟨hi, hz⟩ := hσ.2.1 (k : ℤ)
  have hc' := hi.mul_const r
  refine ⟨(ha.add hc').congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add ha hc', integral_mul_const, hz, zero_mul, add_zero]
  exact hbound

end TetrominoDeposition.Gaussian.Transfer
