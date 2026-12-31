/- Collect the rate, current and evolution clauses at the two ends of the comparison. -/
module

public import TetrominoDeposition.Goe.StationaryBSlice

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace FlatTransfer
open Graphical Cell StationaryB

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure T} [IsProbabilityMeasure μ] {N : T → Counts} {A : T → Bits}
  {α : unitInterval} {v : ℝ → ℝ} {H : T → Heights} {n : ℕ → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

lemma positive_constants (constants : LineConstantsTarget.{0}) (ha : 0 < (α : ℝ))
    {D : ℝ≥0} {Λ : ℝ} (hD : StepVarianceAt.{0} α D) (hΛ : ResponseAt.{0} α D Λ) :
    0 < D ∧ 0 < Λ := by
  obtain ⟨_, _, _, _, _, d, l', book, uniqueD, uniqueΛ, _⟩ := constants α ha
  obtain rfl := uniqueD D hD
  obtain rfl := uniqueΛ Λ hΛ
  exact ⟨book.2.2.2.2.1, book.2.2.2.2.2.2.1⟩

/-- U3 supplies all clauses of the evolution except agreement and zero drift.
Use U4(b) at every duration on this same sequence of scales for zero drift. -/
lemma evolution (stationary : StationaryBTarget)
    (ha : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v) {D : ℝ≥0}
    (hD : StepVarianceAt.{0} α D) (hd : 0 < D) (hm : MarkedClocks α μ N A)
    (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (hk : CandidateField P K) (lim : LatticeLimit μ N A (v 0) n P K)
    (hag : RectangleAgreement P (stepsOf K)) : Evolution P K D :=
  ⟨hk.measurable, hk.off, hk.continuous, hk.translation, hk.slabs, hk.composition,
    hk.strip, hag, zeroDrift_of_slices stationary ha hv hD hd hm hp hn hk lim⟩

/-- The reference already uses the final units. The transpose clause is
available to the proof of the reverse properties through the full field. -/
lemma reference_pair (reference : ReferenceEvolutionTarget)
    (hk : ReferenceField P K) (mean : MeanCurrent P K 2 (1/4)) :
    UnitEvolution P K ∧ ReverseSteps P K := by
  obtain ⟨he,hr⟩ := reference Ω P K hk
  exact ⟨⟨he,mean⟩,hr⟩

end FlatTransfer
end TetrominoDeposition.Goe
