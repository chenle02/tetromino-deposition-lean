/-
Le Chen. Exterior agreement for a refreshed child in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripAgreementPair
public import TetrominoDeposition.Cell.MakeSlides

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

open Chord StripAgreement

/-- Choose the slides once. For almost every fixed exterior, both
the first child and the row replacement satisfy the same section test. -/
theorem stripAgreement : StripAgreement := by
  intro T a l ν _hT c
  obtain ⟨v, K, hv, hk⟩ := moving_plan l c ν
  refine ⟨v, K, hv, hk, ?_⟩
  intro α ρ _ hc W _hW i S F
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure (ρ.map tape) :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hs := spliceRows_mp ht (film_rows_indep hc) S
  have hp : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hr := (refreshChild_mp hc a l v).quasiMeasurePreserving.ae (regular_ae hc.1)
  filter_upwards [Measure.ae_ae_of_ae_prod hr] with f hf
  have h : ∀ᵐ g ∂ρ, regular (frames (refreshChild a l v f g)) ∧ aligned l v c ν g :=
    hf.and (aligned_ae hc hk)
  filter_upwards [hp.quasiMeasurePreserving.ae h, hs.quasiMeasurePreserving.ae h] with p h₁ h₂
  exact compare_pair (T := T) (a := a) (l := l) (ν := ν) W i v f p h₁ h₂

end TetrominoDeposition.Cell
