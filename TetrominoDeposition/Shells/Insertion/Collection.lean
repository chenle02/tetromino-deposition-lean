/-
Le Chen. S6 insertion. Exact marginal and product density bound in the presence of exterior
data. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Support

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} [Fintype I]

def jointEvent (read : Reader) (r : I → Request) (o : I → Origin)
    (J : Finset I) : Set AxisZ :=
  ⋂ i ∈ J, SuccessAt read (r i) (o i)

/-- Exterior data can have any joint law, independent of the ordinary
strip and the independent seeds. Every system reads the same modified
strip. The density bound concerns the output marginal. -/
def OutputLaw.{u} (μ : Measure AxisZ) (read : Reader) (k : Request → Rule)
    (r : I → Request) (o : I → Origin) (J : Finset I) : Prop :=
  let p := ∏ i ∈ J, mass μ read (r i)
  let E := jointEvent read r o J
  let out := changed read k r o J
  MeasurableSet E ∧ 0 < p ∧ μ E = p ∧
    (μ.prod (uniforms I)).map out = ProbabilityTheory.cond μ E ∧
    ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν],
      let R := (μ.prod (uniforms I)).prod ν
      let F := Prod.map out (id : Y → Y)
      R.map F = (ProbabilityTheory.cond μ E).prod ν ∧
      ∀ g : AxisZ × Y → ℝ≥0∞, Measurable g →
        (∫⁻ w, g (F w) ∂R) ≤ p⁻¹ * ∫⁻ w, g w ∂μ.prod ν

/-- The complete family of possible changes is sampled first.
The actual collection is fixed independently of the clocks and draws. -/
def FiniteChanges.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → AxisZ) (μ : Measure AxisZ) (read : Reader) (k : Request → Rule)
    (r : I → Request) : Prop :=
  Sampling.{u} read k r ∧
    ∀ o : I → Origin, ∀ J : Finset I, Compatible r o J →
      OutputLaw.{u} μ read k r o J ∧
      ∀ᵐ w ∂P.prod (uniforms I),
        Correct read r o J (f w.1) (draw read k r o (f w.1) w.2)

end TetrominoDeposition.Shells.Insertion
