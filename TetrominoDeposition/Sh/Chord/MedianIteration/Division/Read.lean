/-
Le Chen. P:sh-chord A4c. Return the flag and reader to the original film. Book, Chapters 14
and 20. Adapted from Cell/StripDivisionRead.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Division.Truncate
public import TetrominoDeposition.Sh.Chord.MedianIteration.VisitChild

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList endsBy rampTail recordScore shifts pairing retainedRows stripAverage windSlides)

namespace Marked

variable {μ : Measure Mark}

open MarkReplace (late)

lemma read {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {a l : Time} {p : SlideList} {W L : ℕ} {B : ℝ}
    {w I U : Film → ℝ} {Z : Catalogue → ℝ}
    (hc : Inputs μ ρ frames flags) (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ)
    (K : ℕ) (hp : endsBy p l) (hW : 0 < W) (hb : 0 ≤ B)
    (hw : Measurable w) (hw₀ : ∀ f, w f = 0 ∨ w f = 1) (hi : w =ᵐ[ρ] I)
    (hx : ∀ f g, w (refreshChild a l p f g) = w f)
    (hz : Measurable Z) (hZ : ∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B)
    (hu : Centered ρ a l p W L Z U) :
    let G := rampTail b m z q ∘ recordScore T u ∘ tape
    let Δ := change (refreshChild a l p) (retainedRows W K)
      (rampReader T u b m z q)
    |pairing ρ G (I * U) - ∑ x ∈ shifts K, pairing ρ G (w * filmDiff ρ a l p W L Z x)|^2 ≤
      (∫ e, Δ e ^ 2 ∂ρ.prod (ρ.prod ρ)) * (∫ f, Z (tape f) ^ 2 ∂ρ) := by
  intro G Δ
  have h := Truncation.truncation μ ρ hc a l p hp W L K B hW hb w (Single.rawRamp T u b m z q) Z hw
    (Eventually.of_forall fun f => by rcases hw₀ f with h|h <;> simp [h])
    (Eventually.of_forall fun f => Eventually.of_forall (hx f))
    (Single.raw_meas T u b m z q) (rampReader_two hc T u b m z q) hz hZ hu.1
  let V := fun f => stripAverage W L (Z ∘ readChild a l p f) (tape (windFilm p (late a f)))
  have he : pairing ρ G (I * U) = pairing ρ G (w * V) := by
    apply integral_congr_ae
    filter_upwards [hi,hu.2] with f h₁ h₂
    change V f = U f at h₂
    simp only [Pi.mul_apply,h₁,h₂]
  have hv : V = fun f => stripAverage W L (Z ∘ readChild a l p f)
      (windSlides p (resumeAt a (tape f))) := by
    funext f
    exact congrArg (stripAverage W L (Z ∘ readChild a l p f)) (tape_wind p (late a f))
  rw [he, hv]
  unfold G
  simp only [original hc]
  exact h.2.2.2.trans (mul_le_mul_of_nonneg_left h.2.2.1
    (integral_nonneg fun _ => sq_nonneg _))

end Marked

end TetrominoDeposition.Sh.Link
