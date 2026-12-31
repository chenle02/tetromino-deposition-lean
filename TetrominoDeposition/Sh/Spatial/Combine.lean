/-
Le Chen. D. One envelope for the three families of constants. This is a conditional
reduction, with the count and weighted price gain estimates still required.
-/
module

public import TetrominoDeposition.Sh.Spatial.Flat
public import TetrominoDeposition.Sh.Spatial.Profile

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma combine {F G : ℝ → ℝ} {c lam : ℝ} (hc : 0 < c) (hl : 0 < lam) (hl' : lam < 1)
    (hF : ∀ q, 1 ≤ q → 0 < F q) (hG : ∀ q, 1 ≤ q → 0 < G q)
    (hf : AnchorFlatMoments.{u} F) (hp : AnchorProfileMoments.{u} c F)
    (hg : AnchorCountMoments.{u} lam G) (hs : AnchorStep.{u}) :
    AnchorSpatialMoments.{u} := by
  let C := fun q => max (F q) (G q)
  refine ⟨⟨c,lam,C,hc,hl,hl',fun q hq => lt_of_lt_of_le (hF q hq) (le_max_left _ _),
    ?_,?_,?_⟩,hs⟩
  · intro q hq n hn Ω _ P _ N h t ht
    obtain ⟨h₁,h₂⟩ := hf q hq n hn Ω P N h t ht
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  · intro ν ha hpast q hq n hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp ν ha hpast q hq n hn
    exact ⟨h₁,h₂,h₃,h₄.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  · intro q hq Ω _ P _ N h t r hr x hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hg q hq Ω P N h t r hr x hx
    have m : G q ≤ C q := le_max_right _ _
    exact ⟨h₁,h₂,h₃,h₄.trans (mul_le_mul m
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right m
        (Real.rpow_nonneg (zero_le_one.trans hx) _))) (Real.exp_pos _).le
        ((hG q hq).le.trans m))⟩

/-- Reduction of V1 to D and D, in anchor units. -/
theorem moments_of_count_and_gains (hw : PathLayer.{u}) (ha : AnchorLayer.{u})
    (hg : AnchorGrowth.{u}) (hs : AnchorStrict.{u}) (hl : AnchorLower.{u})
    {lam : ℝ} {G : ℝ → ℝ} (hlam : 0 < lam) (hlam' : lam < 1)
    (hG : ∀ q, 1 ≤ q → 0 < G q) (hcount : AnchorCountMoments.{u} lam G)
    {C : ℕ → ℝ} (hgain : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)|)^p * anchorPriceGain P N t n a
      Summable g ∧ ∑' a, g a ≤ C p *
        (∫ ω, (1 + |anchorDiff N t n ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2))) :
    AnchorSpatialMoments.{u} := by
  have hm := hw.2.2.2.2.2.1
  have hL := ha.2.2.2.2.1
  obtain ⟨F,hF,hf⟩ := flat_of_gains hm ha.2.2.2.1 hs.2 hl.1 hgain
  obtain ⟨c,hc,hp⟩ := profile_of_flat hm hw.2.2.2.2.2.2.2.1 hL hg.2.1 hs.1 hf hl.2.2
  exact combine hc hlam hlam' hF hG hf hp hcount (step_of_flat hL hm hf)

end TetrominoDeposition.Sh.AnchorMoment
