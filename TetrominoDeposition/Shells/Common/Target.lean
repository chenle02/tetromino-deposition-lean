/-
Le Chen. A common launch under the insertion and free-time obligations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Change
public import TetrominoDeposition.Shells.Free.Estimate
public import TetrominoDeposition.Shells.Diameter.Panels
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Graphical (Counts)
open Variables (Scales)

/-- The same reader and insertion rules serve all scales and centres.
The bound on L and the output density precedes the scale. The level
may use the centre, as the number of lattice sites can vary. -/
def Shared {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ (read : Insertion.Reader) (k : Insertion.Request → Insertion.Rule),
    Insertion.Extraction read ∧
    ∀ m ξ : ℝ, 1 ≤ m → 0 < ξ → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop,
      ∃ b L : ℝ, 0 < b ∧ b ≤ r/2 ∧ L ≤ K*S.B r ∧
      ∀ u y : ℝ, ∃ h : ℝ, 2*m*S.B r ≤ h ∧ h ≤ L ∧
        Change P f μ read k v r (S.B r) (S.W r) m ξ K u y b L h

/-- Conditional on the earlier ordinary inputs, the S5 moment and
the translated insertion theorem. The S0 transfers must be supplied
by proof from the line and finite comparison inputs. -/
def ConditionalCommon.{u} : Prop :=
  Cell.CertificateComparison → LineInput.{u} → Insertion.TranslatedInsertion.{u} →
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let g := Cell.stored N B
      let f := Prod.map g g
      let R := P.prod P
      let Q := P.map g
      let μ := Q.prod Q
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Diameter.ClockLaw μ → Diameter.ConfinedGain μ S (v 0) →
        Interior.Costs R f S v → Free.Estimate μ S (v 0) → Shared R f μ S (v 0)

end TetrominoDeposition.Shells.Common
