/-
Le Chen. T:sh-order, I10f. A strict one-site shortfall from the centred second moment.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Sh.UprightRatiosProofSpatial
public import TetrominoDeposition.Cell.ShortfallSite
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Graphical (shift)

universe u

def PointBound (S : Scales) (v c p t₀ : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t : ℝ) →
      p ≤ P.real {ω | c*S.B t < (t:ℝ)*v - field N t 0 0 ω}

/-- Use the actual mean in the truncation. The one-sided mean bound
then replaces it with the limiting speed times the duration. -/
theorem point {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) (hg : Speed.{u} g)
    (hpre : Preliminary.{u} S.B) :
    ∃ c p t₁ : ℝ, 0 < c ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧ PointBound.{u} S (g 0) c p t₁ := by
  obtain ⟨_,c,C,t₀,_,hc,hC,_,_,mom⟩ := hpre
  refine ⟨2*(c/16),c/(4*(8*C^2/c)),max S.t₀ t₀,by positivity,by positivity,
    le_max_left _ _,?_⟩
  intro Ω _ P _ N hn t ht
  have ht' : 0 < (t:ℝ) := hs.t₀_pos.trans_le ((le_max_left _ _).trans ht)
  have hb := hs.pos t ht'
  let Y := field N t 0 0
  let m := ∫ ω, Y ω ∂P
  obtain ⟨hY,hl,_,_,hu⟩ := mom Ω P N hn t ((le_max_right _ _).trans ht)
  have hj : Integrable (fun ω => (Y ω - m)^2) P :=
    (hY.sub (memLp_const m)).integrable_sq
  have hvar : (∫ ω, (Y ω-m)^2 ∂P) ≤ C^2 * (S.B t)^2 := by
    rw [← mul_pow,← variance_eq_integral hY.aemeasurable,
      ← Real.sq_sqrt (variance_nonneg Y P)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
  obtain ⟨hY',hm,_⟩ := (hg.2.2.2 Ω P N hn).2 0
  refine (Cell.Shortfall.site hb hc (sq_pos_of_pos hC) (hY' t 0) le_rfl hl hj hvar).trans
    (measureReal_mono ?_)
  intro ω hω
  change Y ω < m - 2*(c/16)*S.B t at hω
  change 2*(c/16)*S.B t < (t:ℝ)*g 0 - Y ω
  have : m ≤ (t:ℝ)*g 0 := hm t
  linarith

/-- Move the point estimate to an arbitrary integer before testing
the oscillation around it. -/
lemma point_at {S : Scales} {v c p t₀ : ℝ} (h : PointBound.{u} S v c p t₀)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) {t : Time} (ht : t₀ ≤ (t : ℝ)) (y : ℤ) :
    p ≤ P.real {ω | c*S.B t < (t:ℝ)*v - field N t 0 y ω} := by
  have hd := Ratios.shifted hn y
  refine (h Ω P _ hd t ht).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [Cell.search_event hn,Cell.search_event hd,Ratios.four hn t y,Ratios.four hd t 0]
    with ω hx hy h₁ h₂ he
  have hshift := Cell.scores_shift hx.1 hx.2 M y
  rw [Cell.scores_eq hy.1 hy.2] at hshift
  have e : Cell.scoreFromZero (fun w => shift y (N w)) (fun _ => M) .output 0 0 t ω =
        Cell.scoreFromZero N (fun _ => M) .output 0 (0+y) t ω :=
    congrArg Prod.fst (congrFun (congrFun (congrFun (congrFun hshift 0) (Cell.initialWindow t)) .output) 0)
  rw [e,zero_add] at h₂
  change c*S.B t < (t:ℝ)*v - field (fun w => shift y (N w)) t 0 0 ω at he
  change c*S.B t < (t:ℝ)*v - field N t 0 y ω
  linarith

end TetrominoDeposition.Sh.Upright.Forcing
