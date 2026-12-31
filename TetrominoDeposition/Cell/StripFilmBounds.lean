/-
Le Chen. Exterior cancellation tested on physical clock paths. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFilmLaw
public import TetrominoDeposition.Cell.StripCancelFloor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {ρ : Measure Film} {μ : Measure Catalogue}
  {G J m : Catalogue → ℝ} {E : Set Catalogue} {B : ℝ}

/-- The scalar comparison and the visit test are measurable. Regularity
and the representation by the score are needed only on the original films. -/
lemma film_floor_transfer (ht : MeasurePreserving tape ρ μ)
    (hg : Measurable G) (hj : Measurable J) (hm : Measurable m) (he : MeasurableSet E)
    (hc : ∀ᵐ f ∂ρ, m (tape f) - B ≤ J (tape f) ∧
      J (tape f) ≤ max (m (tape f) - B) (G (tape f)) ∧
      (tape f ∉ E → J (tape f) = max (m (tape f) - B) (G (tape f)))) :
    ∀ᵐ x ∂μ, |J x| ≤ |m x - B| + |G x| ∧
      (0 < G x - J x → x ∈ E) ∧
      max (G x - J x - 2*B) 0 ≤ max (|G x - m x| - B) 0 ∧
      max (J x - G x) 0 ≤ max (|G x - m x| - B) 0 := by
  have hd : Measurable (fun x => m x - B) := hm.sub measurable_const
  have hu : Measurable (fun x => max (m x - B) (G x)) := hd.max hg
  have h : ∀ᵐ x ∂μ, m x - B ≤ J x ∧ J x ≤ max (m x - B) (G x) ∧
      (x ∉ E → J x = max (m x - B) (G x)) := by
    refine film_test ht ?_ hc
    exact (measurableSet_le hd hj).inter ((measurableSet_le hj hu).inter
      (MeasurableSet.imp (p := fun x => x ∉ E) he.compl (measurableSet_eq_fun hj hu)))
  filter_upwards [h] with x hx
  exact ⟨strip_floor_abs hx.1 hx.2.1, strip_residual hx.1 hx.2.1 hx.2.2⟩

end Chord

end TetrominoDeposition.Cell
