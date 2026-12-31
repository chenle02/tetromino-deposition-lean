/-
Le Chen. The common spacing test in two independent records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ComparePower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

open Cell (Certificate Succeeds Accepts Separate)
open scoped ENNReal

variable {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure AxisZ} {f : Ω → AxisZ}

lemma compare_two (hc : Cell.CertificateComparison) (hf : MeasurePreserving f P μ)
    {g : AxisZ → Indicators ι} (hg : Measurable g)
    {ρ : ι → Measure Bool} [∀ i, IsProbabilityMeasure (ρ i)]
    (hp : μ.map g = Measure.pi ρ)
    {A : Set (Fin 2 → Requirement ι)} (hs : ∀ c ∈ A, Separate c)
    {B : Set Cell.Copies} (hb : MeasurableSet B)
    (ht : ∀ᵐ ω ∂P.prod P, ∀ c ∈ A,
      Accepts true (c 0) (g (f ω.1)) → Accepts true (c 1) (g (f ω.2)) →
      (f ω.1,f ω.2) ∈ B) :
    μ (commonTest A g) ≤ (μ.prod μ) B := by
  let E := {x : Indicators ι | Succeeds true A (fun _ => x)}
  let F := {x : Fin 2 → Indicators ι | Succeeds true A x}
  have he : Measure.pi ρ E = μ (commonTest A g) := by
    rw [← hp,Measure.map_apply hg (Set.to_countable E).measurableSet]
    rfl
  have hF := (Set.to_countable F).measurableSet
  have hg' : MeasurePreserving (g ∘ f) P (Measure.pi ρ) :=
    (show MeasurePreserving g μ (Measure.pi ρ) from ⟨hg,hp⟩).comp hf
  have hu := (measurePreserving_finTwoArrow (Measure.pi ρ)).symm.comp (hg'.prod hg')
  rw [← he]
  refine (hc ι (Fin 2) (fun _ => Bool) ρ true A hs).1.trans ?_
  change (Measure.pi (fun _ : Fin 2 => Measure.pi ρ)) F ≤ _
  rw [← hu.measure_preimage hF.nullMeasurableSet,
    ← (hf.prod hf).measure_preimage hb.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [ht] with ω hω hw
  obtain ⟨c,h,hc⟩ := hw
  exact hω c h (hc 0) (hc 1)

end TetrominoDeposition.Shells.Interior
