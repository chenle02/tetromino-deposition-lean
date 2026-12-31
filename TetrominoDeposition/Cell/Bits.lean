module

public import TetrominoDeposition.Cell.FlatTarget
public import TetrominoDeposition.Graphical.Construction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def project (m : Marks) : Bits := fun i => (m i).2

lemma project_measurable : Measurable project :=
  Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)

/-- Project the two-point mark law on the full catalogue to its rule bit. -/
lemma bits_exist.{u} (α : unitInterval) : InputsExist.{u} α := by
  let μ := bernoulliMeasure (cell true) (cell false) α
  obtain ⟨S, m, P, hp, N, B, hN, hB, hi, hind, hl⟩ :=
    graphicalConstruction.{u}.2.1 μ inferInstance
  refine ⟨S, m, P, hp, N, project ∘ B, hN, project_measurable.comp hB,
    hi.comp measurable_id project_measurable,
    hind.comp (fun _ => Prod.snd) (fun _ => measurable_snd), ?_⟩
  have hproj : HasLaw Prod.snd (bernoulliMeasure true false α) μ :=
    ⟨measurable_snd.aemeasurable, map_bernoulliMeasure _ _ _ _⟩
  exact fun i => hproj.comp (hl i)

lemma endpoints (h : MarkedClocks α P N B) :
    (α = 0 → ∀ᵐ ω ∂P, ∀ i, B ω i = false) ∧
    (α = 1 → ∀ᵐ ω ∂P, ∀ i, B ω i = true) := by
  have hb := h.2.2.2.2
  constructor
  · rintro rfl
    refine ae_all_iff.mpr fun i => hasLaw_dirac_iff.mp ?_
    simpa only [bernoulliMeasure_zero] using hb i
  · rintro rfl
    refine ae_all_iff.mpr fun i => hasLaw_dirac_iff.mp ?_
    simpa only [bernoulliMeasure_one] using hb i

end TetrominoDeposition.Cell
