/-
Le Chen. T:sh-order. Assemble V3 of P:sh-variance from the height comparison and
doubling at a single factor. D.
-/
module

public import TetrominoDeposition.Sh.Duration.ChangeUnits
public import TetrominoDeposition.Sh.Duration.HeightPowers
public import TetrominoDeposition.Sh.Duration.Ratio

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Duration

open Graphical
universe u

lemma combine {g b : ℝ → ℝ} {c C t₀ : ℝ}
    (speed : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = g)
    (he : ∀ x, g (-x) = g x)
    (root : ∀ t : ℝ, 0 < t → 0 < b t ∧ t * (g (1/b t) - g 0) = b t ∧
      ∀ x : ℝ, 0 < x → t * (g (1/x) - g 0) = x → x = b t)
    (cont : ContinuousOn b (Ioi 0)) (hm : StrictMonoOn b (Ioi 0))
    (ht : Tendsto b atTop atTop)
    (ha : AntitoneOn (fun r => b r ^ 2 / r) (Ioi 0))
    (hc : 0 < c) (hC : 0 < C) (ht₀ : 1 ≤ t₀) (H : Heights.{u} b c C t₀)
    {J t₂ : ℝ} (hJ : 1 < J) (ht₂ : 1 ≤ t₂)
    (hdbl : ∀ t : ℝ, t₂ ≤ t → 2 * b t < b (J * t)) : AnchorDurations.{u} := by
  have hr : Root g b := fun t h => ⟨(root t h).1,(root t h).2.1⟩
  have hb : ∀ t : ℝ, 0 < t → 0 < b t := fun t h => (hr t h).1
  have upper := (H.variance_upper_iff hc hC ht₀ hb).trans (scaleUpper_iff_quadraticUpper hr cont ht he)
  have lower := (H.variance_lower_iff hc hC ht₀ hb).trans (scaleLower_iff_quadraticLower hr cont ht he)
  refine ⟨g,physical g,?_,increment g,⟨b,hr⟩,
    duration_ratios root hm ha hc hC ht₀ H hJ ht₂ hdbl,
    upper,lower,upper.trans upper_units,lower.trans lower_units⟩
  intro Ω _ P _ N hn
  exact ⟨speed Ω P N hn, speed_units (speed Ω P N hn)⟩

end TetrominoDeposition.Sh.Duration
