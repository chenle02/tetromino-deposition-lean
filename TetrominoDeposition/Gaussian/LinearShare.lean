/-
Le Chen. The linear term from a bounded difference of maxima. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedNoise
public import TetrominoDeposition.Gaussian.SoftLipschitz
public import TetrominoDeposition.Gaussian.GumbelWin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

def leftMass (n : ℕ) (τ : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (X : Profile ℝ) :=
  ∑ i ∈ I, Real.exp (leftScores n f X i / τ)

variable {μ : Law} [IsProbabilityMeasure μ] {n l : ℕ} {I : Finset ℤ}
  {x : ℤ} {B h τ : ℝ}

lemma leftMass_pos (hI : I.Nonempty) (f : ℤ → ℝ) (X : Profile ℝ) :
    0 < leftMass n τ I f X := sum_exp_pos hI _

/-- The auxiliary integrand is bounded by the jump in absolute value.
No unbounded Gumbel maximum has to pass through Fubini. -/
lemma linear_share (hp : ProfileInput μ) (ht : 0 < τ) (hh : 0 < h)
    (hI : I.Nonempty) (hm : AnchorBound μ n l x I hI B) (f : ℤ → ℝ) (c : ℝ) :
    ∃ L : Profile ℝ → ℝ, Integrable L μ ∧ |∫ X, L X ∂μ| ≤ 2*B/h ∧
    ∀ X, |share τ (leftMass n τ I f X) (X x / Real.sqrt n + c) * jumpAt n l x X - L X| ≤
      |jumpAt n l x X| * (h/τ) := by
  obtain ⟨γ,hγ,hg⟩ := gumbel_win hI ht
  let W := noiseStep n l x h I hI f c
  have hi : Integrable (uncurry W) (μ.prod γ) := noiseStep_integrable γ hp hh hI f c
  refine ⟨fun X => ∫ g, W X g ∂γ,hi.integral_prod_left,?_,?_⟩
  · rw [integral_integral_swap hi,← Real.norm_eq_abs]
    have hb : ∀ᵐ g ∂γ, ‖∫ X, W X g ∂μ‖ ≤ 2*B/h := by
      filter_upwards with g
      rw [Real.norm_eq_abs]
      exact noiseStep_conditional hh hI hm f c g
    simpa using norm_integral_le_of_norm_le_const hb
  · intro X
    let z := leftScores n f X
    let b := X x / Real.sqrt n + c
    let A := leftMass n τ I f X
    have he (t : ℝ) : γ.real (rightWin I hI z t) = share τ A t := hg z t
    have hw := slopeMax_sandwich γ hh hI z b
    dsimp only at hw
    rw [he,he] at hw
    have he' := share_lip ht (show 0 < A from leftMass_pos hI f X) (b+h) b
    rw [add_sub_cancel_left,abs_of_pos hh] at he'
    change |share τ A b * jumpAt n l x X - (∫ g, jumpAt n l x X *
      slopeMax h (perturbed I hI z g) (b + g.2) ∂γ)| ≤ _
    rw [integral_const_mul,mul_comm (share _ _ _),← mul_sub,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr hw.1)]
    linarith only [hw.2,(abs_le.mp he').2]

end TetrominoDeposition.Gaussian
