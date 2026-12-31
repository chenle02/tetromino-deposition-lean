/-
Le Chen. S6 insertion. Ordered coupling on a countable Boolean cube. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeCompact
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

private lemma cube_marginal_limit {J : Type} [Countable J] {μ : Measure (CubeBits J)}
    [IsProbabilityMeasure μ] {p : CubePairs J → CubeBits J}
    {ρ : ProbabilityMeasure (CubePairs J)} (hp : Continuous p)
    (h : ∀ I : Finset J, CubeFit μ p I ρ) : (ρ : Measure _).map p = μ := by
  let m (I : Finset J) := μ.map (cubeSlice I)
  have hl : IsProjectiveLimit (α := fun _ : J => Bool) ((ρ : Measure _).map p) m := by
    intro I
    change ((ρ : Measure _).map p).map (cubeSlice I) = _
    rw [Measure.map_map (cube_slice_cont I).measurable hp.measurable]
    exact h I
  have hm : IsProjectiveLimit (α := fun _ : J => Bool) μ m := fun _ => rfl
  have : ∀ I : Finset J, IsFiniteMeasure (m I) := fun I => by
    unfold m
    infer_instance
  exact hl.unique hm

/-- Increasing-event domination gives an ordered coupling of countable bit fields. -/
lemma cube_coupling {J : Type} [Countable J] (μ ν : Measure (J → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (J → Bool), MeasurableSet A → IsUpperSet A → μ.real A ≤ ν.real A) :
    ∃ π : Measure ((J → Bool) × (J → Bool)), IsProbabilityMeasure π ∧
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧ ∀ᵐ w ∂π, w.1 ≤ w.2 := by
  obtain ⟨ρ,hρ⟩ := cube_all_fits μ ν h
  refine ⟨(ρ : Measure (CubePairs J)).map Subtype.val,inferInstance,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst measurable_subtypeVal]
    exact cube_marginal_limit cube_first_cont (fun I => (hρ I).1)
  · rw [Measure.map_map measurable_snd measurable_subtypeVal]
    exact cube_marginal_limit cube_second_cont (fun I => (hρ I).2)
  · apply (ae_map_iff measurable_subtypeVal.aemeasurable cube_order_closed.measurableSet).mpr
    exact Eventually.of_forall fun w => w.property

end TetrominoDeposition.Shells.Insertion
