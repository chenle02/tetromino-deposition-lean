/-
Le Chen. I9c, L:sh-i9. Book, Chapter 20. The iteration follows Sh/Duration/Ratio.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.GradientBound
public import TetrominoDeposition.Sh.UprightInverse.Heights
public import TetrominoDeposition.Sh.UprightInverse.Past
public import TetrominoDeposition.Cell.PhysicalScaleRatioIterate

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical

universe u

lemma preliminary {g b : ℝ → ℝ} (hb : Cell.PhysicalScaleProps g b)
    {c C t₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (ht₀ : 1 ≤ t₀)
    (H : Heights.{u} b c C t₀)
    (dbl : ∃ J t₂ : ℝ, 1 < J ∧ 1 ≤ t₂ ∧ ∀ s : ℝ, t₂ ≤ s → 2 * b s < b (J*s)) :
    Preliminary.{u} b := by
  obtain ⟨J,t₂,hJ,ht₂,d⟩ := dbl
  obtain ⟨a,c₀,T,ha,hc₀,hT,hlo⟩ :=
    Cell.PhysicalScaleRatio.lower_ratio_of_doubling hb.1 hb.2.2.1 hJ ht₂ d
  refine ⟨a,min c c₀,C,max t₀ T,ha,lt_min hc hc₀,hC,ht₀.trans (le_max_left _ _),?_,?_⟩
  · intro s t hs hst
    have hts := (le_max_right _ _).trans hs
    have hs₀ := zero_lt_one.trans_le (hT.trans hts)
    have ht := hs₀.trans_le hst
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hlo s t hts hst)
  · intro Ω _ P _ N h t ht
    have hs := (le_max_left _ _).trans ht
    have hle := mul_le_mul_of_nonneg_right (min_le_left c c₀)
      (hb.1 t (zero_lt_one.trans_le (ht₀.trans hs))).le
    obtain ⟨m,l,L,r,R⟩ := H Ω P N h t hs
    exact ⟨m,hle.trans l,L,hle.trans r,R⟩

/-- The proof of I9c uses the explicit extremal choices built in I9b, which have
the same law after the prescribed translations in space and time. -/
theorem comparison_of (doubling : StrictDoubling.{u}) : UprightComparison.{u} := by
  intro I₁ I₂ I₃ z F Q
  refine ⟨heightVariance,?_⟩
  intro g b hs hb ht _
  obtain ⟨ν,hg,r,hA,hG,hP,C,c,t₀,hC,hc,ht₀,⟨κ,hκ,H⟩,tails⟩ :=
    chosen_exist ⟨anchorLayer,I₁,I₂,I₃,z⟩ UprightScales.flatPathTest F hs hb ht
  have hL := anchorLayer.{u}.2.2.2.2.1
  have hM := anchorLayer.{u}.2.2.2.1
  obtain ⟨D,t₁,hD,_,grad⟩ := gradient_bound hL hM hg r hA hG hP hC hc ht₀ hκ
    (fun Ω _ P _ N h => (tails Ω P N h).2) H
  constructor
  · refine ⟨D,max 1 t₁,hD,le_max_left _ _,?_⟩
    intro μ ha hp Ω _ P _ N h t htime
    obtain rfl := past_unique hA hP ha hp
    exact grad Ω P N h t ((le_max_right _ _).trans htime)
  · obtain ⟨_,_,hd,_,_,hprof⟩ := both_bounds F Q
    obtain ⟨l,A,T,hl,hA',hT,H'⟩ := heights hs hb hA hP hd hprof hC hc
      (fun Ω _ P _ N h => (tails Ω P N h).2) hD grad
    exact preliminary hb hl hA' hT H' (doubling F g b hs hb ht l A T hl hA' hT H')

end TetrominoDeposition.Sh.Upright.Inverse
