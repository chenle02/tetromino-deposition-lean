/-
Le Chen. Sample support and the finite mesh laws used by the comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ComparePower
public import TetrominoDeposition.Shells.Interior.CertDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

open Cell (Tag)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure AxisZ} {f : Ω → AxisZ}

structure GridData (P : Measure Ω) (f : Ω → AxisZ) (μ : Measure AxisZ) : Prop where
  pres : MeasurePreserving f P μ
  reg : ∀ᵐ ω ∂P, RegularAxis (f ω)
  meas : ∀ a b n J, Measurable (grid a b n J)
  law : ∀ {a b : ℝ}, a < b → ∀ n J, μ.map (grid a b n J) =
    Measure.pi (fun i => μ.map (fun X => grid a b n J X i))
  exactness : ∀ {a b : ℝ}, a < b → ∀ᵐ ω ∂P, ∀ n : ℕ,
    GridQuiet a b n (f ω) ∧ ∀ J, GridExact a b n J (f ω)

lemma GridData.probability [IsProbabilityMeasure P] (h : GridData P f μ) :
    IsProbabilityMeasure μ :=
  h.pres.map_eq ▸ (Measure.isProbabilityMeasure_map_iff h.pres.measurable.aemeasurable).mpr
    inferInstance

lemma GridData.bits [IsProbabilityMeasure P] (h : GridData P f μ) (a b : ℝ)
    (n : ℕ) (J : Finset ℤ) (i : GridCoord n J) :
    IsProbabilityMeasure (μ.map (fun X => grid a b n J X i)) := by
  have := h.probability
  exact (Measure.isProbabilityMeasure_map_iff (h.meas a b n J).eval.aemeasurable).mpr
    inferInstance

end TetrominoDeposition.Shells.Interior
