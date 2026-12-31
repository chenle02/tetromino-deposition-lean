/-
Le Chen. Averaging the independent normal displacement over the left profile. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Gaussian.NormalStep
public import TetrominoDeposition.Gaussian.OfferMoment
public import TetrominoDeposition.Gaussian.MeanBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {n l m : ℕ} {I : Finset ℤ} {τ : ℝ}

/-- The expansion point depends only on the left profile. The variance
of the entire block enters before any comparison with the profile. -/
lemma normal_block (μ : Law) [IsProbabilityMeasure μ] (D : ℝ≥0) (d : ℕ)
    (hn : 1 ≤ n) (ht : 0 < τ) (hr : Real.sqrt ((d:ℝ)/n) ≤ τ^3)
    (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ) :
    let F := blockOffer n τ I f c
    let ρ := gaussianReal 0 (d * D)
    MeanBudget μ (fun X =>
      F X 0 + bend τ (∑ i ∈ I, Real.exp ((X i / Real.sqrt n + f i)/τ)) c *
        ((d:ℝ)/n * D) / 2 - (∫ z, F X z ∂ρ)) (thirdAbs D * ((d:ℝ)/n * τ)) := by
  refine MeanBudget.of_bound (g := fun _ => thirdAbs D * ((d:ℝ)/n * τ))
    (integrable_const _) (by simp) ?_
  filter_upwards with X
  have h := normal_step D d hn ht
    (sum_exp_pos (τ := τ) hI (fun i => X i / Real.sqrt n + f i)) c hr
  dsimp only [blockOffer]
  rw [zero_div,zero_add]
  exact h

lemma both_integrable (hp : ProfileInput μ) (D : ℝ≥0) (d : ℕ)
    (ht : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ) :
    let F := blockOffer n τ I f c
    let ρ := gaussianReal 0 (d * D)
    Integrable (fun X : Profile ℝ => F X (X d)) μ ∧
    Integrable (fun p : Profile ℝ × ℝ => F p.1 p.2) (μ.prod ρ) := by
  exact ⟨block_integrable ht hI f c id (fun X => X d) measurable_id
      (measurable_pi_apply _) (fun i => (hp.2.1 i).1) (hp.2.1 d).1,
    block_integrable ht hI f c Prod.fst Prod.snd measurable_fst measurable_snd
      (fun i => (hp.2.1 i).1.comp_fst _) ((gauss_first d D).1.comp_snd _)⟩

end TetrominoDeposition.Gaussian
