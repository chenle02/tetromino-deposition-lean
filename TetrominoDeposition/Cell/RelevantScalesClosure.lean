/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.NumericalWidth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem numericalScales : NumericalScales := by
  intro H K ζ hH hK hz hz' P R v hv he a w T hw hT hB S W r hr
  obtain ⟨hP,hR,_,_,hb⟩ := parameterBounds H K ζ hH hK hz hz'
  have hr' : R^P.τ ≤ 2 := by simpa using hb 1 zero_le_one (by simpa using hH)
  have hd : P.δ ≤ 1/10000 := delta_small hH
  refine ⟨fun _ hs => window_scale hP (exponent_room hH) hR hr' hv he hw hr hT hB hs,?_⟩
  intro hu
  have h₁ := Real.rpow_le_rpow_of_exponent_le hT (rho_exponent (K:=K) (ζ:=ζ) hH)
  have h₂ := relevant_distance hP hv he hT hu
  refine ⟨h₁,h₂,relevant_height hP hd hv he hT hu,?_⟩
  intro s hs
  have h := numerical_height hP hd hv he hT hu hR hB hs
  exact ⟨h.1,h.2,numerical_width hP hd hv he hT hu hR hB hs (h₁.trans h₂)⟩

theorem relevantScales : RelevantScales :=
  ⟨parameterBounds,numericalScales⟩

end TetrominoDeposition.Cell
