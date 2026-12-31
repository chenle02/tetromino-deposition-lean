/-
Le Chen. Averaging deterministic comparisons over an independent row law. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersFinite

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Offers

def Gap (μ ν : Gaussian.Law) (C : ℝ) (F : Profile ℝ → ℝ) : Prop :=
  Integrable F μ ∧ Integrable F ν ∧ |(∫ X, F X ∂μ) - (∫ X, F X ∂ν)| ≤ C

def AtWindow (U : Finset ℤ) (μ ν : Gaussian.Law) (C : ℝ) : Prop :=
  ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ U →
    ∀ f, Gap μ ν C (Gaussian.offered I hI f)

variable {μ ν : Gaussian.Law} {U : Finset ℤ} {C D : ℝ} {F G : Profile ℝ → ℝ}

lemma AtWindow.apply (h : AtWindow U μ ν C) (hf : IsOffer U F) : Gap μ ν C F := by
  obtain ⟨I, hI, f, hU, rfl⟩ := hf
  exact h I hI hU f

lemma Gap.sub (hF : Gap μ ν C F) (hG : Gap μ ν D G) :
    Gap μ ν (C + D) (fun X => F X - G X) := by
  obtain ⟨hf, hf', h⟩ := hF
  obtain ⟨hg, hg', h'⟩ := hG
  refine ⟨hf.sub hg, hf'.sub hg', ?_⟩
  rw [integral_sub hf hg, integral_sub hf' hg']
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

/-- An almost sure comparison with the same constant for every good row. -/
lemma average {α : Type} [MeasurableSpace α] {ρ : Measure α}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {H : α × Profile ℝ → ℝ}
    (hμ : Integrable H (ρ.prod μ)) (hν : Integrable H (ρ.prod ν))
    (h : ∀ᵐ a ∂ρ, |(∫ X, H (a, X) ∂μ) - (∫ X, H (a, X) ∂ν)| ≤ C) :
    |(∫ w, H w ∂ρ.prod μ) - (∫ w, H w ∂ρ.prod ν)| ≤ C := by
  have hi := hμ.integral_prod_left
  have hj := hν.integral_prod_left
  rw [integral_prod _ hμ, integral_prod _ hν, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae (hi.sub hj).abs (integrable_const C) h).trans_eq ?_
  simp

lemma measurable_offered {I : Finset ℤ} (hI : I.Nonempty) (f : ℤ → ℝ) :
    Measurable (Gaussian.offered I hI f) := by
  exact finite_sup hI (fun i (X : Profile ℝ) => X i + f i)
    (p := Measurable) (fun _ ha _ hb => ha.sup hb)
    (fun i _ => (measurable_pi_apply i).add measurable_const)

end Offers

end TetrominoDeposition.Endgame
