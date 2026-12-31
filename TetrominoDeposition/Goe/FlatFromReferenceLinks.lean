/- T:goe-flat. Internal statements needed for the assembly, in the notation of U1 and U3. -/
module

public import TetrominoDeposition.Goe.CandidateTarget
public import TetrominoDeposition.Goe.LatticeTarget
public import TetrominoDeposition.Goe.StationaryBTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace FlatTransfer

/-- U5, L:goe-coupling. The actual limiting candidate admits the agreement
coupling in the original spatial units. -/
def CandidateAgreement : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ, Mix.PhysicalSpeed.{0} α v →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (N : T → Graphical.Counts) (A : T → Cell.Bits), MarkedClocks α μ N A →
    ∀ n : ℕ → ℝ, (∀ j, 0 < n j) → Tendsto n atTop atTop →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
      CandidateField P K → LatticeLimit μ N A (v 0) n P K →
      RectangleAgreement P (stepsOf K)

/-- U7, L:goe-drift, candidate half. The dyadic time and the rewards converge
along the same sequence of positive scales. -/
def CandidateMean : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
    Mix.PhysicalSpeed.{0} α v → StepVarianceAt.{0} α D → ResponseAt.{0} α D Λ →
    0 < D → 0 < Λ →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (N : T → Graphical.Counts) (A : T → Cell.Bits), MarkedClocks α μ N A →
    ∀ n : ℕ → ℝ, (∀ j, 0 < n j) → Tendsto n atTop atTop →
    (∃ h ∈ Icc (1:ℝ) 2, Tendsto (fun j => dyadicTime (n j)) atTop (𝓝 h)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
      CandidateField P K → LatticeLimit μ N A (v 0) n P K → Evolution P K D →
      MeanCurrent P K D (Λ/2)

/-- U7, L:goe-drift, reference half. The full reference strip bound at every
small tolerance is available in addition to the evolution. -/
def ReferenceMean : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
    ReferenceField P K → Evolution P K 2 → MeanCurrent P K 2 (1/4)

/-- U8. Compare two continuum evolutions in the final units. The second
evolution has the reverse properties. No lattice or GOE law occurs here. -/
def EqualAtOne : Prop :=
  ∀ (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Ω → Field) (L : S → Field), UnitEvolution P K → UnitEvolution Q L →
    ReverseSteps Q L →
    IdentDistrib (fun ω => forward (step 1 (K ω)) (fun _ => 0) 0)
      (fun s => forward (step 1 (L s)) (fun _ => 0) 0) P Q

/-- The internal obligations go before the implication. -/
def Assembly : Prop :=
  LineConstantsTarget.{0} → LatticeTarget.{0} → CandidateTarget → StationaryBTarget →
  UnitChangeTarget → ReferenceEvolutionTarget → CandidateAgreement → CandidateMean →
  ReferenceMean → EqualAtOne → FlatFromReference.{0}

end FlatTransfer
end TetrominoDeposition.Goe
