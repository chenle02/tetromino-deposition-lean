/-
Le Chen. T:rc-scales: the ring estimates in terms of the line scales. Book, Chapters 1 and 17.
Statement. The estimates are those inside `crossover_of`.
-/
module

public import TetrominoDeposition.Ring.RcScalesTarget
public import TetrominoDeposition.Endgame.IntegrationClosure
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeJumpClose
public import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical Cell Shells.Variables Crossover

universe u

/-- Two positive solutions of t κ(1/b) = b are equal: x κ(x) is strictly increasing. -/
lemma scale_solution_unique {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v) (hs : StrictSpeedGain v)
    {t b d : ℝ} (hb : 0 < b) (hd : 0 < d) (eb : t * kappa v (1 / b) = b)
    (ed : t * kappa v (1 / d) = d) : b = d := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_mul] at eb
    exact hb.ne eb
  have key : ∀ c : ℝ, 0 < c → t * kappa v (1 / c) = c → 1 / c * kappa v (1 / c) = 1 / t := by
    intro c hc ec
    rw [eq_div_iff ht, mul_assoc, mul_comm (kappa v (1 / c)) t, ec]
    exact one_div_mul_cancel hc.ne'
  have h := (PhysicalScale.scaleProd_strictMonoOn hv hs).injOn
    (Set.mem_Ioi.mpr (one_div_pos.mpr hb)) (Set.mem_Ioi.mpr (one_div_pos.mpr hd))
    ((key b hb eb).trans (key d hd ed).symm)
  exact inv_injective (by simpa only [one_div] using h)

/-- The part of `crossover_of` before the powers are substituted, at one physical scale. -/
theorem scaleEstimates_of_line {α : unitInterval} (ha : 0 < (α : ℝ)) {S : Scales} {v : ℝ → ℝ}
    (phys : S.Physical v) (tails : DirectionBounds.{u} α v S.B)
    (profiles : TwoProfileBounds.{u} α S.B) (increments : FlatSpatialMoments.{u} α)
    (order : FlatOrder.{u} α) : ScaleEstimates.{u} α S.B := by
  obtain ⟨Ω, m, P, hp, N, M, hm⟩ := (flatConstruction.{u}.2.2 α).1
  have line := line_input ha phys tails profiles order hm
  have dirs := physicalDirections.{u} α ha S v phys (pathTest α ha).1 tails
  have moments := shortfallSupply.{u} α v S.B ha (Direction.grows phys) tails profiles increments
  obtain ⟨δ, t₁, q, hδ, _, hq, low⟩ := conditionalShortfall.{u} α ha S.B moments
  obtain ⟨s, F, c, hF, hc, use⟩ := tails
  obtain ⟨hv, pen, _⟩ := use Ω P N M hm
  subst v
  let t₀ := max S.t₀ s
  have h₀ : S.t₀ ≤ t₀ := le_max_left _ _
  obtain ⟨rat, first⟩ := ratios phys h₀
  have upper := fun x y hx hy => (phys.ratios x y (h₀.trans hx) hy).2.1
  have join := (joins.{u} α ha S.B t₀ S.a S.b S.R rat Ω P N M hm dirs).2.1
  obtain ⟨C₁, p₁, h₁, hp₁, j₁⟩ := join 1 le_rfl
  obtain ⟨C₃, p₃, h₃, hp₃, j₃⟩ := join 3 (by norm_num)
  have full := penaltyBridge.{u} Ω P N M _ S.B s F c pen
  refine scale_tables BlockGain.blockGain fixedTable ha first phys.ab phys.b_lt upper
    hF hc hδ hq h₁ hp₁ h₃ hp₃ hm line ?_ (low Ω P N M hm) j₁ j₃ ?_
  · exact fun t ht => full t ((le_max_right _ _).trans ht)
  · exact fun t ht => phys.inverse t (zero_lt_one.trans_le (first.1.trans ht))

/-- **T:rc-scales**, on marked spaces in `Type`, without hypotheses. -/
theorem rcScalesZero : RcScales.{0} := by
  intro α hα
  obtain ⟨⟨S, v, phys, tails, profiles⟩, increments, order⟩ := line_data α hα
    (lineInputs α hα (Endgame.Integration.table Exchange.priceIdentitySupply α hα))
  have hv : CommonVelocityOn.{0} α v := by
    obtain ⟨_, _, _, _, _, use⟩ := tails
    exact fun Ω _ P _ N M hm => (use Ω P N M hm).1
  have hs : StrictSpeedGain v := Speed.strictSpeedGainSupply.{0} α hα v hv
  refine ⟨v, S.B, hv, fun t ht => ⟨phys.pos t ht, phys.inverse t ht⟩, fun t b ht hb eb => ?_,
    scaleEstimates_of_line hα phys tails profiles increments order⟩
  exact scale_solution_unique (PhysicalScale.commonVelocity_props hv).1 hs hb (phys.pos t ht) eb
    (phys.inverse t ht)

end TetrominoDeposition.Ring
