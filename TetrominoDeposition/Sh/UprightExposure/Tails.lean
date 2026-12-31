/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts the tail test in Sh.UprightRatiosTarget for
upright payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Spatial
public import TetrominoDeposition.Shells.SelectedInputs.ExpTail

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

open Graphical (Counts Clocks Time good)
open Anchor (pre)
universe u

lemma flat_passage (paths : UprightPaths.{u}) {n : Counts} (hn : good n)
    (t : Time) (i : ℤ) :
    ∃ j, best (3/4) n full 0 t j i =
      ↑(score (3/4) n full i (Cell.initialWindow t) .output 0) := by
  have hs : Anchor.Span (pre t) (pre 0) :=
    ⟨.inl rfl,.inl rfl,Selected.before_mono (neg_le_neg (NNReal.coe_le_coe.mpr bot_le)),
      (Diameter.splice_before_lt_after _).le⟩
  obtain ⟨⟨p,hp,hi,hg⟩,hmax⟩ := flat_best paths hn t i
  refine ⟨p.finish,?_⟩
  rw [← ((paths.agreement n hn).2 0 t bot_le i).2.1 p.finish]
  rcases (paths.maxima _ hn _ _ hs).1 p.finish i 0 with h|⟨q,hq,hx,hy,he,_,hb⟩
  · exact (h.2.2 ⟨p,hp,hi,rfl⟩).elim
  · rw [he,le_antisymm (hmax ⟨q,hq,hx,rfl⟩) (hg.symm.trans_le (hb p hp hi rfl))]

/-- A single simultaneous upper test and the one-site lower test
control the absolute deviation of any attained local maximum. -/
lemma flat_exponential (paths : UprightPaths.{u}) {v : ℝ} {B : ℝ → ℝ}
    (htail : FixedTails.{u} v B) :
    ∃ τ C t₀ : ℝ, 0 < τ ∧ 0 < C ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t:ℝ) → 0 < B t →
      ∀ J : Set ℤ, J.Nonempty → (∀ i ∈ J, ∀ j ∈ J, |(i:ℝ)-j| ≤ 2*(B t)^2) →
      ∀ Z : Ω → ℝ, AEMeasurable Z P →
        (∀ᵐ ω ∂P, (∃ i ∈ J, Z ω = field N t 0 i ω) ∧ ∀ j ∈ J, field N t 0 j ω ≤ Z ω) →
        Integrable (fun ω => Real.exp (τ*|Z ω-v*t|/B t)) P ∧
          (∫ ω, Real.exp (τ*|Z ω-v*t|/B t) ∂P) ≤ C := by
  obtain ⟨C,c,t₀,hC,hc,ht₀,h⟩ := htail
  have hd : 0 < 1-Real.exp (-(c/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hc)))
  refine ⟨c/2,max (C+C) 1 * Real.exp (c/2) / (1-Real.exp (-(c/2))),
    t₀,half_pos hc,by positivity,ht₀,?_⟩
  intro Ω _ P _ N hn t ht hB J hJ hw Z hz hZ
  obtain ⟨i,hi⟩ := hJ
  simp only [mul_div_assoc (c/2)]
  refine SelectedInputs.exp_of_tail (Y := fun ω => |Z ω-v*t|/B t)
    ((continuous_abs.measurable.comp_aemeasurable (hz.sub (aemeasurable_const (b := v*t)))).div_const _) hc ?_
  intro z hz'
  have hh := (h Ω P N hn t ht z hz').1 J hw
  have hl := (h Ω P _ (shifted hn i) t ht z hz').2 t le_rfl
  rw [add_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hh hl))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hZ,(paths.search.2 _ _ _ hn).1,field_shift hn i 0 t] with ω hm hω he
  intro hw'
  change z < |Z ω - v*t| / B t at hw'
  rcases lt_abs.mp ((lt_div_iff₀ hB).mp hw') with hu|hu
  · obtain ⟨j,hj,he'⟩ := hm.1
    obtain ⟨x,hx⟩ := flat_passage paths hω.1 t j
    refine .inl ⟨0,bot_le,j,hj,x,field N t 0 j ω,hx,?_⟩
    rw [NNReal.coe_zero,sub_zero,mul_comm (t:ℝ),← he']
    exact hu.trans_le (le_add_of_nonneg_right (by positivity))
  · right
    rw [zero_add] at he
    change z * B t < (t:ℝ)*v - _
    rw [he,mul_comm (t:ℝ)]
    linarith only [hu,hm.2 i hi]

end TetrominoDeposition.Sh.Upright.Trace
