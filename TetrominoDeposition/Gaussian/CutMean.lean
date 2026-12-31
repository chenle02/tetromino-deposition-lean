/-
Le Chen. Smoothed scores for the profile to the left and walk to the right. Book, Chapter 16.
The comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.WalkBounds
public import TetrominoDeposition.Gaussian.SmoothMean
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

def joined (x : ℤ) (X Y : Profile ℝ) (i : ℤ) : ℝ :=
  if i ≤ x then X i else X x + (Y i - Y x)

def cutScore (n : ℕ) (τ : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (x : ℤ)
    (p : Profile ℝ × Profile ℝ) : ℝ :=
  smooth I τ (fun i => joined x p.1 p.2 i / Real.sqrt n + f i)

def cutMean (μ ν : Law) (n : ℕ) (τ : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (x : ℤ) :=
  ∫ p, cutScore n τ I f x p ∂μ.prod ν

def smoothScore (n : ℕ) (τ : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (X : Profile ℝ) :=
  smooth I τ (fun i => X i / Real.sqrt n + f i)

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {D : ℝ≥0} {I : Finset ℤ} {τ : ℝ}

lemma smoothScore_integrable (hi : ∀ i, Integrable (fun X : Profile ℝ => X i) μ)
    (ht : 0 < τ) (hI : I.Nonempty) (n : ℕ) (f : ℤ → ℝ) :
    Integrable (smoothScore n τ I f) μ :=
  smooth_integrable hI ht (z := fun i (X : Profile ℝ) => X i / Real.sqrt n + f i)
    (fun i _ => ((measurable_pi_apply i).div_const _).add measurable_const)
    (fun i _ => ((hi i).div_const _).add (integrable_const _))

lemma cutScore_integrable (hp : ProfileInput μ) (hw : Walk ν D) (ht : 0 < τ)
    (hI : I.Nonempty) (n : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    Integrable (cutScore n τ I f x) (μ.prod ν) := by
  let z := fun i (p : Profile ℝ × Profile ℝ) => joined x p.1 p.2 i
  have hm (i : ℤ) : Measurable (z i) := by
    by_cases h : i ≤ x
    · simp only [z,joined,ite_eq_left h]
      exact (measurable_pi_apply i).comp measurable_fst
    simp only [z,joined,ite_eq_right h]
    fun_prop
  have hi (i : ℤ) : Integrable (z i) (μ.prod ν) := by
    by_cases h : i ≤ x
    · simp only [z,joined,ite_eq_left h]
      exact (hp.2.1 i).1.comp_fst ν
    simp only [z,joined,ite_eq_right h]
    exact ((hp.2.1 x).1.comp_fst ν).add (((walk_mean hw i).1.sub (walk_mean hw x).1).comp_snd μ)
  exact smooth_integrable hI ht (z := fun i p => z i p / Real.sqrt n + f i)
    (fun i _ => ((hm i).div_const _).add measurable_const)
    (fun i _ => ((hi i).div_const _).add (integrable_const _))

end TetrominoDeposition.Gaussian
