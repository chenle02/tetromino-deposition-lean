/-
Le Chen. T:sh-order. V2 of P:sh-variance: the inverse scale, its two tails, the path choices
and the gradient bound, with common constants. Named inputs: Q0 and E1–E3 (`Scales.Inputs`), Q4b
(`Scales.FlatPathTest`) and Q9 (`AnchorSpatialMoments`).
-/
module

public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.InverseScale.RuleClosure
public import TetrominoDeposition.Sh.InverseScale.GradientBound

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh

open Graphical Cell InverseScale

universe u

lemma InverseScale.chosen_mono {choose : AnchorPathRule} {v : ℝ} {b : ℝ → ℝ}
    {C C' c t₀ t₁ : ℝ} (h : AnchorChosenPaths.{u} choose v b C c t₀) (hC : C ≤ C')
    (ht : t₀ ≤ t₁) : AnchorChosenPaths.{u} choose v b C' c t₁ := by
  intro t htt
  obtain ⟨h₁, h₂⟩ := h t (ht.trans htt)
  refine ⟨h₁, fun Ω _ P _ N hN a y => ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h₂ Ω P N hN a y
  exact ⟨a₁, a₂, a₃, a₄, fun dir => ⟨(a₅ dir).1, (a₅ dir).2.trans hC⟩⟩

/-- **V2 of P:sh-variance**, from Q0, E1–E3, Q4b and V1. -/
theorem anchorInverseScale_of (hI : Scales.Inputs.{u}) (hQ : Scales.FlatPathTest.{u})
    (hV : AnchorSpatialMoments.{u}) : AnchorInverseScale.{u} := by
  obtain ⟨g, b, ν, hg, hb, hA, hG, hP, C, c, t₀, hC, hc, ht₀, ⟨κ, hκ, hch⟩, H⟩ :=
    chosen_exist hI hQ hV
  obtain ⟨C₁, t₁, hC₁, -, hgrad⟩ := gradient_bound hI.1.2.2.2.2.1 hI.1.2.2.2.1 hg hb hA hG hP
    hC hc ht₀ hκ (fun Ω _ P _ N h => (H Ω P N h).2) hch
  refine ⟨g, b, hb, max C C₁, c, max t₀ t₁, lt_max_of_lt_left hC, hc, lt_max_of_lt_left ht₀, _,
    chosen_mono hch (le_max_left _ _) (le_max_left _ _), ν, hA, hG, hP, fun Ω _ P _ N h => ?_⟩
  obtain ⟨e, hT⟩ := H Ω P N h
  refine ⟨e, tails_mono hT (le_max_left _ _) le_rfl (hC.le.trans (le_max_left _ _))
    (le_max_left _ _), fun t ht => ?_⟩
  obtain ⟨i, l⟩ := hgrad Ω P N h t ((le_max_right _ _).trans ht)
  have t0 : 0 < (t : ℝ) := ht₀.trans_le ((le_max_left _ _).trans ht)
  exact ⟨i, l.trans (div_le_div_of_nonneg_right (le_max_right _ _) (hb.1 t t0).1.le)⟩

end TetrominoDeposition.Sh
