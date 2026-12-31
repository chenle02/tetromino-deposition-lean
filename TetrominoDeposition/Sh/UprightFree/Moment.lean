/-
Le Chen. T:sh-order, I11b. Integrating the A2 tail. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.LayerMoment
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.Upright.A2

/-- Halving the rate gives an inverse-square tail above the cutoff
`exp (-(c₂/2)*d)`. The tail hypothesis includes negative levels. -/
lemma tail_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C c₁ c₂ d : ℝ} {Z : Ω → ℝ} (hC : 1 ≤ C) (hc₁ : 0 < c₁)
    (hm : Measurable Z) (hn : ∀ ω, 0 ≤ Z ω)
    (htail : ∀ h : ℝ, P.real {ω | Real.exp (c₁/2*h) ≤ Z ω} ≤
      min 1 (C * Real.exp (-c₁*h-c₂*d))) :
    Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ 2*C*Real.exp (-(c₂/2)*d) := by
  refine Cell.Chord.layer_moment hm.aemeasurable hn (p := C)
    (by simpa only [probReal_univ] using hC) (Real.exp_pos _) ?_
  intro t ht
  have ht₀ := (Real.exp_pos _).trans ht
  let h := Real.log t / (c₁/2)
  have he : c₁/2*h = Real.log t := mul_div_cancel₀ _ (half_pos hc₁).ne'
  have hp := (htail h).trans (min_le_right _ _)
  rw [he, Real.exp_log ht₀] at hp
  have hs : {ω | t < Z ω} ⊆ {ω | t ≤ Z ω} := fun ω hw => (show t < Z ω from hw).le
  refine (measureReal_mono hs).trans (hp.trans_eq ?_)
  rw [mul_assoc C, sq, ← Real.exp_add, Real.rpow_def_of_pos ht₀, ← Real.exp_add]
  apply congrArg (fun x => C * Real.exp x)
  rw [← he]
  ring

end TetrominoDeposition.Sh.Upright.A2
