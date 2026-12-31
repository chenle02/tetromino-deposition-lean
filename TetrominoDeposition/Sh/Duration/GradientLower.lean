/-
Le Chen. Compare the mean absolute deviation with the stationary profile increment,
then take a short spatial interval. Book, Chapter 20 (V3 of P:sh-variance).
-/
module

public import TetrominoDeposition.Sh.Duration.GradientLaw
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Cell.FixedVarianceRough
public import TetrominoDeposition.Cell.FixedVarianceRadius

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Duration

open Graphical Ages

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Measure (Profile ℝ)} {c C t₀ : ℝ} {K b : ℝ → ℝ}

/-- Cost at either end of the flat interval under the independent
product law. The centering is always the mean at site zero. -/
lemma flat_abs (hN : Clocks P N) (ν : Measure (Profile ℝ)) [IsProbabilityMeasure ν]
    (t : Time) (hint : Integrable (anchorScore N t 0 0) P) (j : ℤ) :
    let f := fun z : Profile ℝ × Ω => xi 1 (N z.2) t 0 j
    let m := anchorMean P N t 0
    Integrable (fun z => |f z - m|) (ν.prod P) ∧
      (∫ z, |f z - m| ∂ν.prod P) = anchorMad P N t 0 := by
  have hl : IdentDistrib (anchorScore N t 0 j) (anchorScore N t 0 0) P P := by
    simpa only [zero_add] using flat_identDistrib hN t j 0
  have he : anchorScore N t 0 j =ᵐ[P] fun ω => xi 1 (N ω) t 0 j := by
    filter_upwards [(depth_and_good hN).2] with ω hω
    exact (xi_eq_score hω t j).symm
  have hx := (IdentDistrib.of_ae_eq hl.aemeasurable_fst he).symm.trans hl
  have hc := hx.comp
    (show Measurable (fun y : ℝ => |y - anchorMean P N t 0|) by fun_prop)
  have hi := hc.integrable_iff.mpr (hint.sub (integrable_const (anchorMean P N t 0))).abs
  have hs : HasLaw Prod.snd P (ν.prod P) := measurePreserving_snd.hasLaw
  exact ⟨hs.integrable_comp hi, (hs.integral_comp hi.aestronglyMeasurable).trans hc.integral_eq⟩

/-- The discrepancy of the two gradients costs at most C/b per bond.
Time invariance supplies the lower bound on the whole increment. -/
lemma mad_interval (hN : Clocks P N) (hν : AnchorAttains.{u} 0 ν)
    (hpg : CommonPast.{u} 0 ν) (hpro : AnchorProfileMoments.{u} c K)
    (hgrad : AnchorGradientBound P N ν b C t₀)
    (t : Time) (ht : t₀ ≤ (t:ℝ)) (hint : Integrable (anchorScore N t 0 0) P)
    (m : ℕ) (hm : 1 ≤ m) :
    c * Real.sqrt m ≤ m * (C / b t) + 2 * anchorMad P N t 0 := by
  let : IsProbabilityMeasure ν := hν.1
  let G := fun (i : ℤ) (z : Profile ℝ × Ω) => run 1 (N z.2) full 0 z.1 t i
  let H := fun (i : ℤ) (z : Profile ℝ × Ω) => xi 1 (N z.2) t 0 i
  have hstat := hν.2.2.2.2.2 Ω P N hN t
  have hi := hν.2.2.2.1 (m : ℤ)
  have hg : Integrable (fun z => G m z - G 0 z) (ν.prod P) := hstat.integrable_comp hi
  have hlo : c * Real.sqrt m ≤ ∫ z, |G m z - G 0 z| ∂ν.prod P :=
    (hpro ν hν hpg 1 le_rfl m hm).2.1.trans_eq
      (hstat.integral_comp hi.abs.aestronglyMeasurable).symm
  exact hlo.trans (Cell.FixedVariance.rough G H (C / b t) (anchorMean P N t 0)
    (anchorMad P N t 0) (flat_abs hN ν t hint)
    (gap_cost hN hν.2.2.1 t (e := C / b t) (hgrad t ht)) m hg)

/-- The radius lemma rounds up the square of c b/(4 C), losing at
most a factor two at large ages. -/
lemma anchorMad_lower (hN : Clocks P N) (hν : AnchorAttains.{u} 0 ν)
    (hpg : CommonPast.{u} 0 ν) (hpro : AnchorProfileMoments.{u} c K)
    (hgrad : AnchorGradientBound P N ν b C t₀)
    (hc : 0 < c) (hC : 0 < C) (t : Time) (ht : t₀ ≤ (t:ℝ))
    (hb : 0 < b t) (hlarge : 1 ≤ c / (4*C) * b t)
    (hint : Integrable (anchorScore N t 0 0) P) :
    (c * (c / (4*C)) / 4) * b t ≤ anchorMad P N t 0 :=
  Cell.FixedVariance.radius_lower hc hC hb hlarge
    (mad_interval hN hν hpg hpro hgrad t ht hint)

end TetrominoDeposition.Sh.Duration
