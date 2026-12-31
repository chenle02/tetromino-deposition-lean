/-
Le Chen. Conditioning the difference quotient on the random offers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedAnchor
public import TetrominoDeposition.Gaussian.TieSlope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} {n l : ℕ} {I : Finset ℤ}
  {x : ℤ} {B h : ℝ}

def noiseStep (n l : ℕ) (x : ℤ) (h : ℝ) (I : Finset ℤ) (hI : I.Nonempty)
    (f : ℤ → ℝ) (c : ℝ) (X : Profile ℝ) (g : TieNoise) :=
  jumpAt n l x X * slopeMax h (perturbed I hI (leftScores n f X) g)
    (X x / Real.sqrt n + c + g.2)

lemma noiseStep_integrable (γ : Measure TieNoise) [IsProbabilityMeasure γ]
    (hp : ProfileInput μ) (hh : 0 < h) (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ) :
    Integrable (uncurry (noiseStep n l x h I hI f c)) (μ.prod γ) := by
  have hi : Integrable (jumpAt n l x) μ :=
    ((hp.2.1 (x+l)).1.sub (hp.2.1 x).1).div_const _
  have hm : Measurable (uncurry (noiseStep n l x h I hI f c)) := by
    have mx (i : ℤ) : Measurable (fun X : Profile ℝ => X i) := measurable_pi_apply i
    exact (((mx (x+l)).sub (mx x)).div_const (Real.sqrt n) |>.comp measurable_fst).mul
      (slopeMax_meas
        (perturbed_meas hI (fun w : Profile ℝ × TieNoise => leftScores n f w.1)
          Prod.snd (fun i => (((mx i).div_const _).add measurable_const).comp measurable_fst)
          measurable_snd)
        (((((mx x).div_const _).add measurable_const).comp measurable_fst).add
          (measurable_snd.comp measurable_snd)) h)
  refine (hi.abs.comp_fst γ).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  change ‖noiseStep n l x h I hI f c p.1 p.2‖ ≤ |jumpAt n l x p.1|
  rw [Real.norm_eq_abs,noiseStep,abs_mul]
  obtain ⟨h₀,h₁⟩ := slopeMax_bounds hh (perturbed I hI (leftScores n f p.1) p.2)
    (p.1 x / Real.sqrt n + c + p.2.2)
  rw [abs_of_nonneg h₀]
  exact mul_le_of_le_one_right (abs_nonneg _) h₁

lemma noiseStep_conditional (hh : 0 < h) (hI : I.Nonempty)
    (hm : AnchorBound μ n l x I hI B) (f : ℤ → ℝ) (c : ℝ) (g : TieNoise) :
    |∫ X, noiseStep n l x h I hI f c X g ∂μ| ≤ 2 * B / h := by
  let F := fun i => f i + g.1 i
  let R := fun t X => jumpAt n l x X * anchored n x I hI F t X
  have eq : (fun X => noiseStep n l x h I hI f c X g) =
      fun X => (R (c+g.2+h) X - R (c+g.2) X) / h := by
    funext X
    have hs : perturbed I hI (leftScores n f X) g = I.sup' hI (leftScores n F X) := by
      simp only [perturbed,leftScores,F,add_assoc]
      rfl
    unfold noiseStep R anchored slopeMax
    rw [hs,add_assoc (X x / Real.sqrt n) c g.2,add_assoc (X x / Real.sqrt n) (c+g.2) h]
    ring
  obtain ⟨h₁,b₁⟩ := hm F (c+g.2+h)
  obtain ⟨h₀,b₀⟩ := hm F (c+g.2)
  rw [eq,integral_div,integral_sub h₁ h₀,abs_div,abs_of_pos hh]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hh.le
  rw [two_mul]
  exact add_le_add b₁ b₀

end TetrominoDeposition.Gaussian
