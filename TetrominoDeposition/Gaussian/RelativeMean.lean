/-
Le Chen. Recenter at the current cut before averaging the right offset. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutSplit
public import TetrominoDeposition.Gaussian.TailAverage
public import TetrominoDeposition.Gaussian.OfferMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure ν] {D : ℝ≥0}

lemma relative_mean (hp : ProfileInput μ) (n : ℕ) (x : ℤ) {g : Profile ℝ → ℝ}
    (hg : Integrable g μ) :
    (∫ X : Profile ℝ, X x / Real.sqrt n + g (relative x X) ∂μ) = ∫ X, g X ∂μ := by
  have hl : HasLaw (relative x) μ μ :=
    ⟨(Measurable.of_eval fun i => (measurable_pi_apply (x+i)).sub
      (measurable_pi_apply x)).aemeasurable,hp.2.2.1 x⟩
  have hi : Integrable (fun X => g (relative x X)) μ := hl.integrable_comp hg
  rw [integral_add ((hp.2.1 x).1.div_const _) hi, integral_div, (hp.2.1 x).2, zero_div, zero_add]
  exact hl.integral_comp hg.aestronglyMeasurable

lemma tailBid_indep (hw : Walk ν D) (n : ℕ) (τ : ℝ) (R : Finset ℤ)
    (f : ℤ → ℝ) (x : ℤ) (d : ℕ) :
    Measurable (tailBid n τ R f (x+d)) ∧
      IndepFun (tailBid n τ R f (x+d)) (fun Y : Profile ℝ => Y (x+d) - Y x) ν := by
  have hm : Measurable (smoothScore n τ R f) :=
    smooth_meas R τ (z := fun i (Y : Profile ℝ) => Y i / Real.sqrt n + f i)
      (fun i _ => ((measurable_pi_apply i).div_const _).add measurable_const)
  have hf : Measurable (future (x+d)) := Measurable.of_eval fun i =>
    (measurable_pi_apply (max (x+d) i)).sub (measurable_pi_apply (x+d))
  exact ⟨hm.comp hf, (walk_tail_indep hw x d).symm.comp hm measurable_id⟩

lemma blockMean_strong (μ : Law) [IsProbabilityMeasure μ] (n : ℕ) (τ : ℝ)
    (L : Finset ℤ) (f : ℤ → ℝ) :
    StronglyMeasurable (fun p : ℝ × ℝ => ∫ X, blockOffer n τ L f p.1 X p.2 ∂μ) := by
  let F := fun p : (ℝ × ℝ) × Profile ℝ => blockOffer n τ L f p.1.1 p.2 p.1.2
  have hm : Measurable F := by
    unfold F blockOffer
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'

end TetrominoDeposition.Gaussian
