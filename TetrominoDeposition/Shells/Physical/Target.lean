/-
Le Chen. The conclusions of S1–S4 on the physical line law, from the line inputs, each
named once. Book, Chapter 16: P:tt-shells with its supports (S1–S4), P:tt-common among them.
The four conditional statements are those of `Variables.Target`, `Diameter.Target`,
`Selected.Target` and `Interior.Target`; this statement only names their hypotheses once, on
one law and one scale.
-/
module

public import TetrominoDeposition.Shells.Variables.Target
public import TetrominoDeposition.Shells.Diameter.Target
public import TetrominoDeposition.Shells.Selected.Target
public import TetrominoDeposition.Shells.Interior.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Physical

open Cell (AxisZ)
open Graphical (Counts)
open Variables (Scales)

/-- S1 on one law and one scale. -/
def ShellsOutput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Cell.RecordZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ d e p : ℝ, 0 < d → d < e → e < p → Variables.Conclusion P g S v d e p

/-- S2 on one law and one scale. -/
def DiameterOutput (μ : Measure AxisZ) (S : Scales) : Prop :=
  ∀ p K κ : ℝ, 1 ≤ p → 1 ≤ K → κ ∈ Ioo (0:ℝ) (1/2) →
    Diameter.SmallInterval μ S p K κ ∧ Diameter.PairCut μ S K ∧ Diameter.PairLayers μ S K

/-- The conclusions of S1, S2, S3 and S4 for the clocks of one clock space,
at its velocity and one scale `S`. The hypotheses are the line reader, the
physical scale, the costs of one slab, the five fields of `Diameter.Inputs`
(the scale being the first), the three line estimates of the interior and
the two fixed-score inputs of the selected winner. Each is the output of one
supplier; nothing is assumed about contenders, exchanges or meetings. -/
def PhysicalShells.{u} : Prop :=
  LineInput.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let g := Cell.stored N B
      let f := Prod.map g g
      let R := P.prod P
      let μ := (P.map g).prod (P.map g)
      let v := Cell.velocity P N (Cell.marks ∘ B)
      let X := Selected.flat N B
      ∀ S : Scales, S.Physical v →
        Variables.LineCosts (P.map g) S v →
        Diameter.ClockLaw (R.map f) → Diameter.Ordinary R f S (v 0) →
        Diameter.Bins R f S (v 0) → Diameter.ConfinedGain (R.map f) S (v 0) →
        Interior.PairControl R f S (v 0) → Interior.Force R f S (v 0) → Interior.Costs R f S v →
        Selected.Fixed P S (v 0) X → Selected.Heights P X R f →
          ShellsOutput P g S (v 0) ∧ DiameterOutput μ S ∧
          (Selected.Loss P X R f S (v 0) ∧ Selected.Selection R f ∧ Selected.Exposure μ (v 0) ∧
            Selected.Frequent R f S ∧ Selected.Common R f S) ∧
          (Interior.Cover μ S ∧ Interior.Separation μ S ∧ Interior.CloseLimit μ S (v 0) ∧
            Interior.Inside μ S)

end TetrominoDeposition.Shells.Physical
