/-
Le Chen. T:sh-order, II. Spatial oscillations and normalized negative parts. Based on
Sh.UprightRatiosProofSpatial and Statistics. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Windows
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

open Endgame

universe u

lemma spatial {C : ℝ → ℝ} (hC : ∀ p, 1 ≤ p → 0 < C p)
    (h : AnchorFlatMoments.{u} C) : Spatial.{u} := by
  refine ⟨fun p => (C p)^(p:ℝ),?_⟩
  intro Ω _ P _ N hn t ht p hp y m hm
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ := one_pos.trans_le hp'
  let X := fun ω => anchorScore N t 0 (y+m) ω - anchorScore N t 0 y ω
  have hsp := h p hp' m hm Ω P _ (Anchor.shift_clocks hn y) t (one_pos.trans_le ht)
  have he (i : ℤ) (ω : Ω) :
      anchorScore (fun r => shift y (N r)) t 0 i ω = anchorScore N t 0 (i+y) ω :=
    congrArg (fun f : AnchorField => (f i (initialWindow t)).2 .output 0)
      (Anchor.field_shift (n := N ω) one_mem y)
  simp only [he,zero_add,add_comm (m:ℤ) y] at hsp
  obtain ⟨hy,hY⟩ := hsp
  have h₀ := (ENNReal.ofReal_pos.mpr hp₀).ne'
  refine ⟨hy.aestronglyMeasurable.aemeasurable,?_,?_⟩
  · simpa only [ENNReal.toReal_ofReal hp₀.le,Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hy.aestronglyMeasurable h₀ ENNReal.ofReal_ne_top).2 hy
  · rw [lpNorm_eq_integral_norm_rpow_toReal h₀ ENNReal.ofReal_ne_top
      hy.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le] at hY
    simp only [Real.norm_eq_abs] at hY
    have h₁ : 0 ≤ ∫ ω, |X ω|^(p:ℝ) ∂P := integral_nonneg fun _ => by positivity
    have h₂ := Real.rpow_le_rpow (Real.rpow_nonneg h₁ (p:ℝ)⁻¹) hY hp₀.le
    rwa [← Real.rpow_mul h₁,inv_mul_cancel₀ hp₀.ne',Real.rpow_one,
      Real.mul_rpow (hC p hp').le (Real.sqrt_nonneg _)] at h₂

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma loss {X : Ω → ℝ} {m b c : ℝ} (hb : 0 < b) (hX : Integrable X P)
    (hm : (∫ ω, X ω ∂P) ≤ m)
    (hl : c*b ≤ ∫ ω, |X ω - ∫ a, X a ∂P| ∂P) :
    c/2 ≤ ∫ ω, max (-((X ω - m)/b)) 0 ∂P := by
  let Z := fun ω => (∫ a, X a ∂P) - X ω
  have hi : Integrable Z P := (integrable_const _).sub hX
  have h₀ : (∫ ω, Z ω ∂P) = 0 := by
    simp [Z,integral_sub (integrable_const _) hX]
  have h₁ : c*b ≤ 2 * ∫ ω, max (Z ω) 0 ∂P := by
    have h₂ := integral_abs_eq_two_mul_integral_posPart_sub_integral hi
    rw [h₀,sub_zero] at h₂
    simp only [PosPart.posPart] at h₂
    rw [← h₂]
    simpa only [Z,abs_sub_comm] using hl
  have hj := (((hX.sub (integrable_const m)).div_const b).neg.sup (integrable_const 0))
  have h₂ : (∫ ω, max (Z ω) 0 ∂P) ≤ ∫ ω, b*max (-((X ω - m)/b)) 0 ∂P := by
    refine integral_mono (hi.sup (integrable_const 0)) (hj.const_mul b) fun ω => ?_
    rw [mul_max_of_nonneg _ _ hb.le,mul_zero,mul_neg,mul_div_cancel₀ _ hb.ne']
    exact max_le_max (by dsimp [Z]; linarith only [hm]) le_rfl
  rw [integral_const_mul] at h₂
  apply le_of_mul_le_mul_left _ hb
  linarith only [h₁,h₂]

lemma statistics {g B : ℝ → ℝ} (hs : FlatComparison.Speed.{u} g)
    (hB : Cell.PhysicalScaleProps g B) (hw : Windows.{u} g B)
    {c C t₁ : ℝ} (hc : 0 < c) (ht₁ : 1 ≤ t₁) (hL : Duration.Heights.{u} B c C t₁) :
    Statistics.{u} g B := by
  obtain ⟨t₀,A,a,hA,ha,hw⟩ := hw
  refine ⟨c/2,2*Cell.FixedVariance.weight A a,max t₀ t₁,by positivity,?_⟩
  intro Ω _ P _ N hn t ht
  obtain ⟨ht₀,ht'⟩ := max_le_iff.mp ht
  have hb := hB.1 t (one_pos.trans_le (ht₁.trans ht'))
  have hi := anchorInt hn t 0 0
  have hm := (speedFacts hn).2.1 t 0
  rw [hs Ω P N hn] at hm
  have hj := hi.sub (integrable_const ((t:ℝ)*g 0))
  obtain ⟨h2,hb2⟩ := Cell.FixedVariance.second hj.aemeasurable hA ha hb
    (flat_tail hn (hw Ω P N hn) t ht₀ hb)
  refine ⟨hj.div_const _,?_,loss hb hi hm (hL Ω P N hn t ht').2.2.1,?_,?_⟩
  · unfold flatOrigin
    rw [integral_div,integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hb.le
  · simpa only [flatOrigin,div_pow,Pi.sub_apply] using h2.div_const (B t ^ 2)
  · simp only [flatOrigin,div_pow,integral_div]
    exact (div_le_iff₀ (by positivity)).mpr hb2

end TetrominoDeposition.Sh.PhysicalScale
