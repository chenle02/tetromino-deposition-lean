/-
Le Chen. T:width-classification. Integrate after centring by the run's own mean. Book, Chapter
7.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassification.Quiet
public import TetrominoDeposition.FiniteRing.WidthClassification.Sums

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing.Width

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

lemma fixed (ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z)
    (hp : interactionMass μ = 0) (n : ℕ) :
    (∫ ω, widthSq (height (Z ω) n) ∂P) =
      (1 - 1 / (L : ℝ)) * ((n : ℝ) / L) * heightMoment μ 2 ∧
    variance (originColumn Z n) P =
      n * (heightMoment μ 2 / L - heightMoment μ 1 ^ 2 / (L : ℝ) ^ 2) := by
  have hL : 1 < L := by have := ha.1; omega
  let U (x : ZMod L) (ω : Ω) := height (Z ω) n x - mean (height (Z ω) n)
  have hx (x : ZMod L) : Integrable (fun ω => U x ω ^ 2) P ∧
      (∫ ω, U x ω ^ 2 ∂P) = n * ((1 - 1 / (L : ℝ)) * (heightMoment μ 2 / L)) := by
    obtain ⟨_,_,hm,hv⟩ := moments μ x
    obtain ⟨h₂,e,v⟩ := sums hz (fun a => delta x a - (pieceHeight a.2 : ℝ)/L) n
      (U := U x) (by filter_upwards [quiet hp hz] with ω hω using centered hL hω n x)
    rw [hm,mul_zero] at e
    rw [variance_eq_sub h₂,e,hm,hv] at v
    exact ⟨h₂.integrable_sq,by simpa using v⟩
  constructor
  · change (∫ ω, (∑ x, U x ω ^ 2) / (L : ℝ) ∂P) = _
    rw [integral_div,integral_finsetSum _ (fun x _ => (hx x).1)]
    simp only [fun x => (hx x).2,Finset.sum_const,Finset.card_univ,ZMod.card,
      nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (show (L : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne L))]
    ring
  · have v := (sums hz (delta 0) n (U := originColumn Z n)
      (by filter_upwards [quiet hp hz] with ω hω using total hL hω n 0)).2.2
    rwa [(moments μ (0 : ZMod L)).1,(moments μ (0 : ZMod L)).2.1,div_pow] at v

end TetrominoDeposition.FiniteRing.Width
