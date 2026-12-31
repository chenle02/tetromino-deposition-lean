/- Le Chen. B2–B4, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Early.Reach
public import TetrominoDeposition.Sh.CutMass.CrudeMoments

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

open Search

namespace Polynomial

/-- R grows linearly in the excess parameter. The probability bound only
uses the search tail and the null set of irregular clocks. -/
lemma transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) {d : Data} (ht : 1 ≤ (d.T : ℝ))
    {X : Ω → ℝ} {A y : ℝ} (hy : 0 ≤ y)
    (h : ∀ R : ℝ, R = 2*(d.T : ℝ)*(1+y) → (d.T : ℝ) ≤ R →
      ∀ ω, good (N ω) → Short d (N ω) R → ‖X ω‖ ≤ 10^12 * A * (1+y)^4) :
    P.real {ω | 10^12 * A * (1+y)^4 < ‖X ω‖} ≤ 300 * Real.exp (-2*y) := by
  let R := 2*(d.T:ℝ)*(1+y)
  have hR : (d.T : ℝ) ≤ R := by unfold R; nlinarith
  have h₂ : 1 + 2*y ≤ R := by unfold R; nlinarith
  have hnull : P.real {ω | ¬good (N ω)} = 0 := by
    rw [Measure.real, ae_iff.mp (depth_and_good hN).2, ENNReal.toReal_zero]
  have hs : {ω | 10^12 * A * (1+y)^4 < ‖X ω‖} ⊆
      {ω | ¬Short d (N ω) R} ∪ {ω | ¬good (N ω)} := by
    intro ω hω
    by_cases hg : good (N ω)
    · exact Or.inl (fun hs => not_lt_of_ge (h R rfl hR ω hg hs) hω)
    exact Or.inr hg
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  rw [hnull,add_zero]
  refine (short_prob hN ht hR).trans ?_
  calc
    _ ≤ 300 * Real.exp 1 * Real.exp (-R) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

end Polynomial

end TetrominoDeposition.Sh.Cuts.Parts
