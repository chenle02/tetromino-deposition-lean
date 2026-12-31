/-
Le Chen. Conditional statement of P:tt-shells. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Paths
public import TetrominoDeposition.Shells.Variables.Slab

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Copies RecordZ)
open Graphical (Counts)

/-- Pull back path assertions to the original pair of pairs. The coordinate
sigma algebra on integer records need not see path regularity itself. -/
def sampled {Ω : Type*} (f : Ω → RecordZ) (w : (Ω × Ω) × (Ω × Ω)) : Copies :=
  ((f w.1.1, f w.1.2), (f w.2.1, f w.2.2))

/-- All tail, frequency and path clauses refer to this one family. -/
def Conclusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → RecordZ)
    (S : Scales) (v d e p : ℝ) : Prop :=
  let Q := P.map f
  let μ := Q.prod Q
  let M := μ.prod μ
  ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ (U : Readers) (G : ℝ → Set Copies),
      LocalTests S.B M U ∧ Exponential M U ∧ Rare M U ρ ∧ Frequency M U ρ d e ∧
      (∀ D, 1 ≤ D → ∀ᵐ w ∂(P.prod P).prod (P.prod P), sampled f w ∈ G D) ∧
      PathBounds S.B v U G ρ d e p

/-- Conditional on the ordinary line reader, the physical scale estimates
and the single-slab input, with the actual law and its velocity. No input
here is a simultaneous estimate under exchanges. -/
def ConditionalShells.{u} : Prop :=
  LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let f := Cell.stored N B
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → LineCosts (P.map f) S v →
        ∀ d e p : ℝ, 0 < d → d < e → e < p →
          Conclusion P f S (v 0) d e p

end TetrominoDeposition.Shells.Variables
