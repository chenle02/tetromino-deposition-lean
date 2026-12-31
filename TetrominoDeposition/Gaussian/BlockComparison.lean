/-
Le Chen. Matching both expansions at the same origin and variance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.ProfileBlock
public import TetrominoDeposition.Gaussian.NormalBlock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {n l m : ℕ} {I : Finset ℤ}
  {τ C K Q B : ℝ} {D : ℝ≥0}

lemma block_comparison (hp : ProfileInput μ) (hw : WaveBound μ C)
    (hn : 1 ≤ n) (hl : 1 ≤ l) (hm : 1 ≤ m) (hh : 0 < (l:ℝ)/n)
    (ht : 0 < τ) (htu : τ ≤ 1) (hr : Real.sqrt ((m:ℝ)*(l/(n:ℝ))) ≤ τ^3)
    (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ)
    (hb : ∀ j < m, AnchorBound μ n l ((j*l:ℕ):ℤ) I hI B)
    (hk : 2*B/(l/(n:ℝ)) ≤ K*((l/(n:ℝ))*τ))
    (hi : Integrable (squareError D l m 0) μ)
    (he : (∫ X, squareError D l m 0 X ∂μ) ≤ Q * τ^4) :
    let h := (l:ℝ)/n
    let ρ := gaussianReal 0 ((m:ℝ≥0) * l * D)
    let F := blockOffer n τ I f c
    Integrable (fun X : Profile ℝ => F X (X ((m*l:ℕ) : ℤ))) μ ∧
    Integrable (fun p : Profile ℝ × ℝ => F p.1 p.2) (μ.prod ρ) ∧
    |(∫ X : Profile ℝ, F X (X ((m*l:ℕ) : ℤ)) ∂μ) -
      (∫ p : Profile ℝ × ℝ, F p.1 p.2 ∂μ.prod ρ)| ≤
      (K + 3*(1+C+C) + (1+Q) + thirdAbs D) * (m*h) * τ := by
  let ρ := gaussianReal 0 (↑(m*l:ℕ) * D)
  have hρ : gaussianReal 0 ((m:ℝ≥0) * l * D) = ρ := by unfold ρ; rw [Nat.cast_mul]
  dsimp only
  rw [hρ]
  obtain ⟨hi₁,hi₂⟩ := both_integrable (n := n) hp D (m*l) ht hI f c
  refine ⟨hi₁,hi₂,?_⟩
  have ht₁ := profile_block hp hw hl hm hh ht htu hr hI f c hb hk hi he
  have ht₂ := normal_block μ D (m*l) hn ht ((sqrt_block m l n).le.trans hr) hI f c
  dsimp only at ht₁ ht₂
  rw [show (↑(m*l:ℕ):ℝ)/n = (m:ℝ) * (l/(n:ℝ)) by rw [Nat.cast_mul,mul_div_assoc]] at ht₂
  rw [integral_prod _ hi₂]
  refine MeanBudget.compare ?_ hi₁ hi₂.integral_prod_left
  refine (ht₁.add ht₂).congr ?_ (le_of_eq (by ring))
  filter_upwards with X
  exact sub_add_sub_cancel _ _ _

end TetrominoDeposition.Gaussian
