/-
Copyright (c) 2026 Le Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Le Chen
-/
/-
Local port from Le Chen’s airy1-gumbel-lean, 3ede111e78e8b55f663a308de0329c5fede96eae,
contrib/Airy1GumbelContrib/FddMeasure/BoxCdf.lean.
Imports adapted to the Lean 4.37.1 module system. See PORT-NOTES.md and NOTICE.md.
Only measurableSet_orthant is needed. The orthant is in FlatTasepCdfDefs.
-/
module

public import TetrominoDeposition.Goe.FlatTasepCdfDefs
public import Mathlib.Analysis.BoxIntegral.Partition.Additive
public import Mathlib.Analysis.BoxIntegral.Partition.Measure
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open BoxIntegral Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace AiryFdd

section Corners

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem measurableSet_orthant (x : ι → ℝ) : MeasurableSet (orthant x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Iic
end Corners
end AiryFdd
