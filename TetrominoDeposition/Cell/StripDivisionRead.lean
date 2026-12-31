/-
Le Chen. Read the omitted covariance on the original film. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionOmitted
public import TetrominoDeposition.Cell.StripTruncationClosure
public import TetrominoDeposition.Cell.StripVisitsEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

def Centered (ρ : Measure Film) (a l : Time) (p : SlideList) (W L : ℕ)
    (Z : Counts × Bits → ℝ) (U : Film → ℝ) : Prop :=
  let V := fun f => stripAverage W L (Z ∘ readChild a l p f)
  (∀ᵐ f ∂ρ, (∫ x, V f x ∂ρ.map tape) = 0) ∧
  (fun f => V f (tape (windFilm p (late a f)))) =ᵐ[ρ] U

lemma read {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {a l : Time} {p : SlideList} {W L : ℕ} {B : ℝ}
    {w I U : Film → ℝ} {Z : Counts × Bits → ℝ}
    (hc : MarkedClocks α ρ frames flags) (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ)
    (K : ℕ) (hp : endsBy p l) (hW : 0 < W) (hb : 0 ≤ B)
    (hw : Measurable w) (hw₀ : ∀ f, w f = 0 ∨ w f = 1) (hi : w =ᵐ[ρ] I)
    (hx : ∀ f g, w (refreshChild a l p f g) = w f)
    (hz : Measurable Z) (hZ : ∀ᵐ f ∂ρ, |Z (frames f,flags f)| ≤ 2*B)
    (hu : Centered ρ a l p W L Z U) :
    let G := rampTail b m z q ∘ recordScore T u ∘ tape
    let Δ := StripTruncation.change (refreshChild a l p) (retainedRows W K)
      (StripReplacement.reader T u b m z q)
    |pairing ρ G (I * U) - ∑ x ∈ shifts K, pairing ρ G (w * filmDiff ρ a l p W L Z x)|^2 ≤
      (∫ e, Δ e ^ 2 ∂ρ.prod (ρ.prod ρ)) * (∫ f, Z (frames f,flags f) ^ 2 ∂ρ) := by
  intro G Δ
  have h := stripTruncation α ρ hc a l p hp W L K B hW hb w (rampReader T u b m z q) Z hw
    (Eventually.of_forall fun f => by rcases hw₀ f with h|h <;> simp [h])
    (Eventually.of_forall fun f => Eventually.of_forall (hx f))
    (rampReader_meas T u b m z q) (rampReader_two hc T u b m z q) hz hZ hu.1
  let V := fun f => stripAverage W L (Z ∘ readChild a l p f) (tape (windFilm p (late a f)))
  have he : pairing ρ G (I * U) = pairing ρ G (w * V) := by
    apply integral_congr_ae
    filter_upwards [hi,hu.2] with f h₁ h₂
    change V f = U f at h₂
    simp only [Pi.mul_apply,h₁,h₂]
  rw [he]
  unfold G
  simp only [StripVisits.original hc]
  exact h.2.2.2.trans (mul_le_mul_of_nonneg_left h.2.2.1
    (integral_nonneg fun _ => sq_nonneg _))

end StripDivision

end TetrominoDeposition.Cell
