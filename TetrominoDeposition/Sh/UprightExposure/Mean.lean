/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Shells.Selected.DeficitMean for upright
payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Tails
public import TetrominoDeposition.Sh.UprightExposure.Blocks

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Diameter (slab)

open Graphical (Counts Clocks Time)
open Selected (deficit_compare deficit_upper deficit_scale deficit_major)

universe u

lemma mean_gap (paths : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ}
    (hs : S.Physical g) (hv : Speed.{u} g)
    (htail : FixedTails.{u} (g 0) S.B) (hpre : Preliminary.{u} S.B) :
    ∃ d K t₁ : ℝ, 0 < d ∧ 0 < K ∧ S.t₀ ≤ t₁ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₁ ≤ (t:ℝ) →
      d*S.B t ≤ g 0*t - (∫ ω, field N t 0 0 ω ∂P) ∧
      g 0*t - (∫ ω, field N t 0 0 ω ∂P) ≤ K*S.B t := by
  obtain ⟨τ,C,t₀,hτ,hC,_,hh⟩ := flat_exponential paths htail
  obtain ⟨_,c,_,t₂,_,hc,_,_,_,hp⟩ := hpre
  obtain ⟨m,θ,hm,hθ,hu,hg⟩ := deficit_scale hs hc hτ C
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  refine ⟨(c^2*θ^2/64)/((1+c*θ/8)*θ),C/τ,max S.t₀ (max t₀ t₂),by positivity,
    div_pos hC hτ,le_max_left _ _,?_⟩
  intro Ω _ P _ N hn t ht
  obtain ⟨hts,ht₀,ht₂⟩ := (and_congr Iff.rfl max_le_iff).mp (max_le_iff.mp ht)
  have hi := ((hv.2.2.2 Ω P N hn).2 0).1
  have expBound (s : Time) (h : (t:ℝ) ≤ s) :=
    hh Ω P N hn s (ht₀.trans h) (hs.pos _ (zero_lt_one.trans_le (hs.t₀_ge.trans (hts.trans h))))
      {0} (singleton_nonempty _) (by
        intro i hi₀ j hj₀
        obtain rfl := mem_singleton_iff.mp hi₀
        obtain rfl := mem_singleton_iff.mp hj₀
        simp only [sub_self,abs_zero]
        positivity) _ (hi s 0).aemeasurable (ae_of_all _ fun _ =>
        ⟨⟨0,rfl,rfl⟩,by intro j hj; rw [mem_singleton_iff.mp hj]⟩)
  have hx := expBound t le_rfl
  have hy := expBound (m*t) (by
    rw [NNReal.coe_mul,NNReal.coe_natCast]
    exact le_mul_of_one_le_left t.2 hm')
  simp only [NNReal.coe_mul,NNReal.coe_natCast] at hy
  have hb := hs.pos t (zero_lt_one.trans_le (hs.t₀_ge.trans hts))
  have ha := (div_pos hθ hb).le
  refine ⟨deficit_compare (hi t 0) hb hc hθ hm (hp Ω P N hn t ht₂).2.1 ?_ ?_,
    deficit_upper (hi t 0) hb hτ hx.1 hx.2⟩
  · simp only [mul_sub,Real.exp_sub]
    exact (field_exp hn t _).div_const _
  · apply le_trans (field_blocks hn t (g 0*t) m ha)
    rw [show (m:ℝ)*(g 0*t) = g 0*(m*t) by ring]
    exact (deficit_major ha (hg t hts) hy.1 hy.2).trans hu

end TetrominoDeposition.Sh.Upright.Trace
