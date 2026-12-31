/-
Le Chen. Shift the common low event and obtain its confined local consequence. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Translate
public import TetrominoDeposition.Ring.ShiftLow.Local
public import TetrominoDeposition.Ring.ConditionalLow.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Lift Intervals

/-- Conditional on the same line estimates as ConditionalLow. Both
translations preserve the common probability floor. Restriction to
the local test and relaxation of its threshold can only increase it. -/
theorem shiftLow.{u} : ShiftLow.{u} := by
  intro α ha
  obtain ⟨exist,hlow⟩ := conditionalLow.{u} α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc δ t₁ p hδ hp D K hD hK
  obtain ⟨S,η,hS,hη,hbound⟩ := hlow B t₀ a R A c hr hA hc δ t₁ p hδ hp D K hD hK
  refine ⟨S,η,hS,hη,?_⟩
  intro Ω _ P _ N M hm v hpen hshort L _ hL s t hst hs z
  rw [← NNReal.coe_sub hst] at hs ⊢
  intro b h G
  obtain ⟨_,hl,hw⟩ := hbound Ω P N M hm hpen hshort (t-s) hs
  have hL' : 3 ≤ L := by omega
  obtain ⟨mg,eg⟩ := translated_band hm hL' hst z (D*b^2) h
  have hg : η ≤ P.real G := (hl.trans (hw L hL).2).trans_eq eg.symm
  refine ⟨mg,hg,?_⟩
  intro d e _ he J hj
  exact local_of_band hm hL' hst hj
    (mul_nonneg (zero_le_one.trans hD) (sq_nonneg b)) he hg

end TetrominoDeposition.Ring
