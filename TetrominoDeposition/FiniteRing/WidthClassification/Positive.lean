/-
Le Chen. T:width-classification at positive interaction mass. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassificationTarget
public import TetrominoDeposition.Ring.InvariantClosure
public import TetrominoDeposition.Ring.RelaxationClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace TetrominoDeposition.FiniteRing.Width

open Graphical TetrominoDeposition.Ring

private lemma of_spread {L : ℕ} [NeZero L] {μ : Measure Mark}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type} [Preorder ι]
    (hp : 0 < interactionMass μ) (F : ι → Ω → Surface L) (z : ℝ) (r : ι → ℝ)
    (hs : ∀ i, Spread μ P (F i))
    (he : ∀ i, |(∫ ω, widthSq (F i ω) ∂P) - z| ≤ r i)
    (hr : Tendsto r atTop (𝓝 0)) :
    WidthCriterion (fun i => ∫ ω, widthSq (F i ω) ∂P) (interactionMass μ) := by
  refine ⟨⟨fun _ => hp, fun _ => ⟨rangeBound L μ, fun i => ?_⟩⟩,
    ⟨fun _ => hp, fun _ => ⟨z, ?_⟩⟩⟩
  · have hn : 0 ≤ ∫ ω, widthSq (F i ω) ∂P := integral_nonneg fun _ => widthSq_nonneg _
    rw [abs_of_nonneg hn]
    exact (hs i).2.2.1.trans (hs i).2.2.2
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hr
    rw [Real.dist_eq]
    exact he i

lemma positive {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Stream L} (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hz : IID P (letterLaw L μ) Z) :
    WidthCriterion (fun n : ℕ => ∫ ω, widthSq (height (Z ω) n) ∂P) (interactionMass μ) ∧
    (∀ N : Time → Ω → ℕ, (∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧
      HasLaw (N t) (poissonMeasure (L * t)) P) →
      WidthCriterion (fun t => ∫ ω, widthSq (height (Z ω) (N t ω)) ∂P) (interactionMass μ)) := by
  obtain ⟨π,hπ,_⟩ := invariantProfile L μ ha hp
  obtain ⟨g,hg,hm⟩ := atom_of_mass hp
  obtain ⟨hρ,hu⟩ := chance_bounds ha hm
  obtain ⟨sc,st⟩ := (ringSpread L μ ha hp).2 Ω P Z hz
  obtain ⟨ec,et⟩ := widthConvergence L μ ha π hπ g hg hm Ω P Z hz
  let ρ := resetChance L μ g
  constructor
  · refine of_spread hp (fun n ω => height (Z ω) n) (saturated π)
      (fun n : ℕ => 2 * rangeBound L μ * Real.sqrt ((1-ρ)^(n/(2*L)))) sc ec ?_
    have hd : Tendsto (fun n : ℕ => n/(2*L)) atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      filter_upwards [eventually_ge_atTop (k*(2*L))] with n hn
      exact (Nat.le_div_iff_mul_le (show 0 < 2*L by have := NeZero.pos L; omega)).mpr hn
    have hq : 0 ≤ 1-ρ := sub_nonneg.mpr (hu.trans (by norm_num))
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq (sub_lt_self _ hρ)).comp hd
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ht.sqrt.const_mul (2 * rangeBound L μ)
  · intro N hN
    refine of_spread hp (fun t ω => height (Z ω) (N t ω)) (saturated π)
      (fun t : Time => 4 * rangeBound L μ * Real.exp (-ρ * t / 4))
      (fun t => st (N t) (hN t).1 (hN t).2.1 t (hN t).2.2)
      (fun t => et (N t) (hN t).1 (hN t).2.1 t (hN t).2.2) ?_
    have hc : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have hp' : 0 < ρ := hρ
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hc.const_mul_atTop (show 0 < ρ/4 by positivity))
    simpa only [Function.comp_def, div_mul_eq_mul_div, neg_div, neg_mul, mul_zero] using
      ht.const_mul (4 * rangeBound L μ)

end TetrominoDeposition.FiniteRing.Width
