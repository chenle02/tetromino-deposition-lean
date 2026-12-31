/-
Le Chen. Restrict the retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClipTranslationsTarget
public import TetrominoDeposition.Cell.StripCancelTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

/-- One division, after integration over the exterior of each child.
J lists retained child and strip pairs. The parent flag w and the visit
E refer to the same original record. A is the third level event and F
is failure of the range estimate on this partition. The ramp change
under fresh replacement may be realized on a second space. -/
def StripRestrict.{v} : Prop :=
  ∀ (Ω Ξ : Type v) [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (ι : Type) (J : Finset ι) (B S R π C : ℝ),
    0 ≤ B → B ≤ 2*S → 1 ≤ R → 0 ≤ π → 1 ≤ C → (J.card:ℝ) ≤ 3*R^12 →
    ∀ (A F : Set Ω), NullMeasurableSet A P → NullMeasurableSet F P →
      P.real A ≤ C*π → P.real F ≤ R^(-(12000:ℝ))*π →
    ∀ (G : Ω → ℝ) (w D : ι → Ω → ℝ) (E : ι → Set Ω) (Δ : ι → Ξ → ℝ),
      let V := fun i => (E i).indicator (fun ω => w i ω * |D i ω|)
      let H := fun i ξ => max (|Δ i ξ| - B) 0
      (∀ i ∈ J, NullMeasurableSet (E i) P ∧ AEMeasurable (w i) P ∧
        (∀ᵐ ω ∂P, w i ω = 0 ∨ w i ω = 1) ∧
        P.real {ω | w i ω = 1 ∧ ω ∉ A} ≤ C*R^(-(10000:ℝ))*π ∧
        Integrable (D i) P ∧ (∀ᵐ ω ∂P, |D i ω| ≤ 4*B) ∧
        Integrable (Δ i) Q ∧ excessMoments Q (Δ i) B R π C S ∧
        |pairing P G (w i * D i)| ≤ 2*B * (∫ ω, V i ω ∂P) + 8*B * ∫ ξ, H i ξ ∂Q) →
      let U := A \ F
      let L := fun ω => ∑ i ∈ J, V i ω
      NullMeasurableSet U P ∧ P.real U ≤ C*π ∧ Integrable L P ∧
      (∑ i ∈ J, 8*B * ∫ ξ, H i ξ ∂Q) ≤ 48*C*R^(-(7988:ℝ))*S^2*π ∧
      2*B * (∫ ω in Uᶜ, L ω ∂P) ≤ 96*(C+1)*R^(-(9988:ℝ))*S^2*π ∧
      (∑ i ∈ J, |pairing P G (w i * D i)|) ≤
        2*B * (∫ ω in U, L ω ∂P) +
          48*C*R^(-(7988:ℝ))*S^2*π + 96*(C+1)*R^(-(9988:ℝ))*S^2*π

end TetrominoDeposition.Cell
