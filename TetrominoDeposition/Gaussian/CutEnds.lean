/-
Le Chen. The two endpoints of the comparison of smoothed maxima. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutMean
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {D : ℝ≥0} {I : Finset ℤ} {τ : ℝ} {x : ℤ}

lemma smooth_congr {u v : ℤ → ℝ} (h : ∀ i ∈ I, u i = v i) :
    smooth I τ u = smooth I τ v := by
  unfold smooth
  congr 2
  exact Finset.sum_congr rfl (fun i hi => by rw [h i hi])

lemma cut_right (μ ν : Law) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) (τ : ℝ)
    (f : ℤ → ℝ) (hx : ∀ i ∈ I, i ≤ x) :
    cutMean μ ν n τ I f x = ∫ X, smoothScore n τ I f X ∂μ := by
  have e : cutScore n τ I f x = fun p => smoothScore n τ I f p.1 :=
    funext fun p => smooth_congr fun i hi => by simp [joined,hx i hi]
  rw [cutMean,e,integral_fun_fst,probReal_univ,one_smul]

lemma cut_left (hp : ProfileInput μ) (hw : Walk ν D) (n : ℕ)
    (ht : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) (hx : ∀ i ∈ I, x ≤ i) :
    cutMean μ ν n τ I f x = ∫ Y, smoothScore n τ I f Y ∂ν := by
  let U := fun p : Profile ℝ × Profile ℝ => p.1 x - p.2 x
  have hu : Integrable U (μ.prod ν) :=
    ((hp.2.1 x).1.comp_fst ν).sub ((walk_mean hw x).1.comp_snd μ)
  have he : (∫ p, U p ∂μ.prod ν) = 0 := by
    unfold U
    rw [integral_sub ((hp.2.1 x).1.comp_fst ν) ((walk_mean hw x).1.comp_snd μ),
      integral_fun_fst (fun X : Profile ℝ => X x),integral_fun_snd (fun Y : Profile ℝ => Y x),
      (hp.2.1 x).2,(walk_mean hw x).2,smul_zero,smul_zero,sub_zero]
  have e : cutScore n τ I f x =
      fun p => U p / Real.sqrt n + smoothScore n τ I f p.2 := by
    funext p
    rw [smoothScore, ← smooth_add hI ht]
    refine smooth_congr fun i hi => ?_
    have h : joined x p.1 p.2 i = U p + p.2 i := by
      unfold joined U
      split
      · rename_i hi'
        rw [le_antisymm hi' (hx i hi)]
        ring
      · ring
    rw [h,add_div,add_assoc]
  have hs := smoothScore_integrable (fun i => (walk_mean hw i).1) ht hI n f
  rw [cutMean,e, integral_add (hu.div_const _) (hs.comp_snd μ), integral_div,he,
    zero_div,zero_add,integral_fun_snd,probReal_univ,one_smul]

end TetrominoDeposition.Gaussian
