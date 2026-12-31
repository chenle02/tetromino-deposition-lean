/-
Copyright (c) 2026 Le Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Le Chen
-/
/-
Extracted from Le Chen's airy1-gumbel-lean, 3ede111e78e8b55f663a308de0329c5fede96eae. The
declarations below are unchanged from FddMeasure/BoxCdf.lean and FddMeasure/FlatTasep.lean.
The imports and file layout are local. See Airy1GumbelContrib/LICENSE and
Airy1GumbelContrib/NOTICE.md.
-/
module

public import TetrominoDeposition.Goe.FlatTasepDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace AiryFdd

/-- The closed lower orthant with upper endpoint `b`. -/
def orthant {ι : Type*} (b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Set.Iic (b i))

noncomputable def bfpKappa : ℝ := (2 : ℝ) ^ (4 / 3 : ℝ) / 3
noncomputable def bfpLabel (N : ℕ) (u : ℝ) : ℤ :=
  ⌊(N : ℝ) / 6 + bfpKappa ^ 2 * u * (N : ℝ) ^ (2 / 3 : ℝ)⌋
noncomputable def bfpCenter (N : ℕ) (u : ℝ) : ℝ :=
  -2 * bfpKappa ^ 2 * u * (N : ℝ) ^ (2 / 3 : ℝ)
noncomputable def bfpScale (N : ℕ) : ℝ := bfpKappa * (N : ℝ) ^ (1 / 3 : ℝ)
noncomputable def bfpCut (N : ℕ) (u x : ℝ) : ℤ :=
  ⌈bfpCenter N u - bfpScale N * x⌉

/-- The scaled observation map uses particle labels at a common lattice observation time. -/
noncomputable def flatTasepObservation (N : ℕ) (I : Finset ℝ) :
    (I.image (bfpLabel N) → ℤ) → (I → ℝ) :=
  fun y u => (bfpCenter N u - (y ⟨bfpLabel N u, Finset.mem_image_of_mem _ u.2⟩ : ℝ)) / bfpScale N

/-- Push the flat lattice law forward by the centred and rescaled particle positions of
Borodin–Ferrari–Prähofer, Theorem 2.5. At time zero this still defines a pushforward, using
total division in the observation map. -/
noncomputable def flatTasepLaw (N : ℕ) (I : Finset ℝ) : Measure (I → ℝ) :=
  (flatPosLaw N (I.image (bfpLabel N))).map (flatTasepObservation N I)

/-- The lower-orthant probability of the rescaled finite vector. -/
noncomputable def flatTasepCdf (N : ℕ) (I : Finset ℝ) (x : I → ℝ) : ℝ :=
  (flatTasepLaw N I).real (orthant x)

end AiryFdd
