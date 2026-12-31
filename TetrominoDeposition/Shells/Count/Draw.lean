/-
Le Chen. Data of one successful change with its original input test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Setup
public import TetrominoDeposition.Shells.Insertion.ActualCode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Insertion (Seeds uniforms)

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The output and seed refer to just one member of the family.
The probability over seeds is a statement on original samples. -/
structure Draw (P : Measure Ω) (f : Ω → AxisZ) (μ : Measure AxisZ)
    (v r B W C ξ K : ℝ) (z : Centre) where
  G : Set AxisZ
  H : Set AxisZ
  out : AxisZ × Seeds Unit → AxisZ
  meas : MeasurableSet G
  inside : (Common.box z.1 z.2 r W).Local (fun X => X ∈ G)
  prob : 1-ξ ≤ μ.real G
  target : MeasurableSet H
  action : Measurable out
  density : ∀ (Y : Type u) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν],
    ∀ g : AxisZ × Y → ℝ≥0∞, Measurable g →
      (∫⁻ w, g (Prod.map out id w) ∂(μ.prod (uniforms Unit)).prod ν) ≤
        ENNReal.ofReal K * ∫⁻ w, g w ∂μ.prod ν
  chance : ∀ᵐ w ∂P, f w ∈ G → 1/2 ≤ (uniforms Unit).real {s | out (f w,s) ∈ H}
  effect : ∀ᵐ w ∂P.prod (uniforms Unit), out (f w.1,w.2) ∈ H →
    ∃ b L h, L ≤ K*B ∧ Good v r B W C z b L h (f w.1) (out (f w.1,w.2))

end TetrominoDeposition.Shells.Count
