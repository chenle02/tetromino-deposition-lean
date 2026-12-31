/- Le Chen. V.1. One-site deficit, adapting Shells.Selected.deficit_mean to the anchor law. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Loss.Tail
public import TetrominoDeposition.Sh.CutMass.Meetings.Loss.Blocks
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Shells.Selected.DeficitScale
public import TetrominoDeposition.Shells.Selected.DeficitMoment
public import TetrominoDeposition.Shells.Selected.DeficitCompare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss

open Graphical Shells Anchor
open Shells.Variables (Scales)
open ProbabilityTheory
open scoped NNReal
open Sh.SlabCost (cost)

universe u

open Shells.Selected (deficit_compare deficit_major deficit_scale)

variable {g : ℝ → ℝ} {S : Scales}

/-- Both comparisons use the same speed. Only positive times are used
to identify the inverse scale. -/
lemma common_data (hg : Speed.{u} g) (hs : S.Physical g)
    (q10 : AnchorInverseScale.{u}) (q11 : AnchorDurations.{u}) :
    ∃ C c l D T : ℝ, 0 < c ∧ 0 < l ∧ S.t₀ ≤ T ∧
      Duration.Heights.{u} S.B l D T ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → AnchorInverseTails P N (g 0) S.B C c T := by
  obtain ⟨g',b,hb,C,c,t₀,_,hc,_,_,_,_,_,_,_,hV⟩ := q10
  obtain ⟨g'',_,hw,_,_,⟨_,l,D,t₁,_,hl,_,_,hH⟩,_⟩ := q11
  obtain ⟨Ω,_,P,_,N,_,hmarks⟩ := Cell.bits_exist.{u} 1
  have he : anchorSpeed P N = g := funext (hg Ω P N hmarks.1)
  have he' : g' = g := (hV Ω P N hmarks.1).1.symm.trans he
  have he'' : g'' = g := (hw Ω P N hmarks.1).1.symm.trans he
  subst g' g''
  have hr : Duration.Root g S.B := fun t ht => ⟨hs.pos t ht,hs.inverse t ht⟩
  refine ⟨C,c,l,D,max S.t₀ (max t₀ t₁),hc,hl,le_max_left _ _,?_,?_⟩
  · intro X _ μ _ M hM t ht
    exact (hH S.B hr).2 X μ M hM t (le_trans (le_max_right _ _) ((max_le_iff.mp ht).2))
  · intro X _ μ _ M hM T hT s hsT z hz
    have hp := zero_lt_one.trans_le (hs.t₀_ge.trans (max_le_iff.mp hT).1)
    have heq : S.B T = b T := (hb.1 T hp).2.2 _ (hs.pos _ hp) (hs.inverse _ hp)
    dsimp only
    rw [heq]
    exact (hV X μ M hM).2.1 T (max_le_iff.mp (max_le_iff.mp hT).2).1 s hsT z hz

/-- The block count and the Laplace parameter are chosen before the
probability space, using only the physical ratios and the moment bounds. -/
lemma site_gap (hs : S.Physical g) {C c l D T : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hT : S.t₀ ≤ T) (hH : Duration.Heights.{u} S.B l D T) :
    ∃ e : ℝ, 0 < e ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → AnchorInverseTails P N (g 0) S.B C c T →
          ∀ t : Time, T ≤ (t:ℝ) →
            e*S.B t ≤ g 0*t - (∫ ω, anchorScore N t 0 0 ω ∂P) := by
  obtain ⟨m,θ,hm,hθ,hu,hg⟩ := deficit_scale hs hl (half_pos hc) (bound C c)
  refine ⟨(l^2*θ^2/64)/((1+l*θ/8)*θ),by positivity,?_⟩
  intro Ω _ P _ N hn htail t ht
  have hp := zero_lt_one.trans_le (hs.t₀_ge.trans (hT.trans ht))
  have hB := hs.pos _ hp
  have ha := (div_pos hθ hB).le
  have hx := hH Ω P N hn t ht
  refine deficit_compare (hx.1.integrable (by norm_num)) hB hl hθ hm hx.2.2.1 ?_ ?_
  · simp only [mul_sub,Real.exp_sub]
    exact (anchorMoments.2 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hn
      (Cell.initialWindow t) 0 .output 0 _ ha).1.div_const _
  · have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hmt : (t:ℝ) ≤ ((m*t:Time):ℝ) := by
      rw [NNReal.coe_mul,NNReal.coe_natCast]
      exact le_mul_of_one_le_left hp.le hm'
    have hy := peak_exp hn htail hc (m*t) (ht.trans hmt)
      (hs.pos _ (hp.trans_le hmt)) 0 le_rfl (sq_nonneg _)
    simp only [Nat.floor_zero,height_zero,NNReal.coe_mul,NNReal.coe_natCast] at hy
    apply le_trans (blocks hn t (g 0*t) hm ha)
    rw [show (m:ℝ)*(g 0*t) = g 0*(m*t) by ring]
    exact (deficit_major ha (hg _ (hT.trans ht)) hy.1 hy.2).trans hu

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Loss
