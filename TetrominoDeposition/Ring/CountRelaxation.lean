/-
Le Chen. Common-future estimate for the unbounded width observable. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Difference
public import TetrominoDeposition.Ring.InvariantClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)} {g : Mark}

lemma stationary_spread (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hs : Stationary μ π) : Spread μ π id := by
  obtain ⟨τ,_,_,_,hu,_,ht⟩ := invariantProfile L μ ha hp
  rwa [hu π hs]

lemma width_count (ha : Admissible L μ) (hs : Stationary μ π)
    (hg : Cell.interacting g) (hm : 0 < μ.real {g}) (n : ℕ) :
    |(∫ z, widthSq (height z n) ∂streamLaw L μ) - saturated π| ≤
      2 * rangeBound L μ * blockError L (resetChance L μ g) n := by
  have : IsProbabilityMeasure π := hs.1.1
  have hp := mass_of_atom hg hm
  have h := stream_iid L μ
  let Q := π.prod (streamLaw L μ)
  let a := blockError L (resetChance L μ g) n
  let X := fun z : Stream L => widthSq (height z n)
  let R := fun f : Surface L => halfRange f ^ 2
  let D := (noReset L g n).indicator (1 : Stream L → ℝ)
  have hr := stationary_spread ha hp hs
  have hf := ((ringSpread L μ ha hp).2 _ _ id h).1 n
  have HX : HasLaw (Prod.snd : Surface L × Stream L → _) (streamLaw L μ) Q :=
    measurePreserving_snd.hasLaw
  have HY : HasLaw (evolve n) π Q := ⟨(evolve_meas n).aemeasurable,hs.count ha n⟩
  have ix : Integrable X (streamLaw L μ) := hf.1
  have iy : Integrable widthSq π := hr.1
  have ir : Integrable R π := hr.2.1
  have id' : Integrable D (streamLaw L μ) :=
    (integrable_const (1:ℝ)).indicator (noReset_meas _ _ _)
  have hv : 0 < 1-resetChance L μ g := by
    have hu := (chance_bounds ha hm).2
    linarith
  have ha' : 0 < a := Real.sqrt_pos.mpr (pow_pos hv _)
  change |(∫ z, X z ∂streamLaw L μ) - ∫ f, widthSq f ∂π| ≤ _
  rw [← HX.integral_comp ix.aestronglyMeasurable,← HY.integral_comp iy.aestronglyMeasurable]
  refine average_difference (HX.integrable_comp ix) (HY.integrable_comp iy)
    (ir.mul_prod id') ha' ?_ ?_ ?_ ?_
  · rw [HX.integral_comp ix.aestronglyMeasurable]
    exact hf.2.2.1.trans hf.2.2.2
  · rw [HY.integral_comp iy.aestronglyMeasurable]
    exact hr.2.2.1.trans hr.2.2.2
  · rw [integral_prod_mul,show (∫ z, D z ∂streamLaw L μ) =
        (streamLaw L μ).real (noReset L g n) from integral_indicator_one (noReset_meas _ _ _),
      noReset_mass ha hg hm,show a^2 = (1-resetChance L μ g)^(n/(2*L)) from
        Real.sq_sqrt (pow_nonneg hv.le _)]
    exact mul_le_mul_of_nonneg_right hr.2.2.2 (pow_nonneg hv.le _)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (h.fits_ae ha),
    Measure.quasiMeasurePreserving_snd.ae (forget ha hg hm n)] with p hw he
  apply weighted_difference (widthSq_nonneg _) (widthSq_nonneg _)
  change (Real.sqrt (widthSq (height p.2 n)) - Real.sqrt (widthSq (evolve n p)))^2 ≤ R p.1 * D p.2
  by_cases hh : p.2 ∈ noReset L g n
  · rw [show D p.2 = 1 from indicator_of_mem hh _,mul_one,evolve,widthSq_relative,
      sub_sq_comm,← sq_abs]
    have hb := width_contraction (hw n) p.1 0
    rw [sub_zero] at hb
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  · rw [show D p.2 = 0 from indicator_of_notMem hh _,mul_zero,
      show evolve n p = evolve n (0,p.2) from he hh p.1 0,evolve,widthSq_relative]
    simp [height]

end TetrominoDeposition.Ring
