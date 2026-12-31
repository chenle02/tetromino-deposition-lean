/-
Le Chen. T:power-upper, the proof. At a positive fraction the first two displays are
`UniformStrict` and `UniformSaving`, read through the scores of T:mix-order. At fraction zero
they are limits along positive fractions, with the same constants. The third display is
`PowerUpper`. One γ serves both bounds: the smaller of the two. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Ages.StickyClock
public import TetrominoDeposition.Mix.FractionLimitTarget
public import TetrominoDeposition.Mix.PowerUpperTarget
import TetrominoDeposition.Mix.FractionZero
import TetrominoDeposition.Mix.Frac.Speed
import TetrominoDeposition.Mix.FullOrder.Norm
import TetrominoDeposition.Mix.Order.Scores
import TetrominoDeposition.Mix.PaySumClosure
import TetrominoDeposition.Mix.PowerClosure
import TetrominoDeposition.Mix.SingleJoin
import TetrominoDeposition.Mix.SpeedBridge
import TetrominoDeposition.Mix.UpperJoin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

namespace PowerUpperProof

open FullOrderNorm FractionZero

/-- The means of a continuous function of polynomial growth of one score converge along the
fractions, at every slope. The case of slope zero is `FractionZero.score_limit`. -/
lemma score_limit_at (L : FractionLimits.{u}) {α : ℕ → unitInterval} {β : unitInterval} {v : ℝ}
    (hα : Tendsto α atTop (𝓝 β)) {S : ℕ → Type u} [∀ n, MeasurableSpace (S n)]
    {P : ∀ n, Measure (S n)} [∀ n, IsProbabilityMeasure (P n)] {G : ∀ n, S n → ℝ≥0 → ℝ}
    (h : ∀ n, IsScore (α n) v (P n) (G n)) {S' : Type u} [MeasurableSpace S'] {Q : Measure S'}
    [IsProbabilityMeasure Q] {G' : S' → ℝ≥0 → ℝ} (h' : IsScore β v Q G') (s : ℝ≥0)
    {F : ℝ → ℝ} (cF : Continuous F) (gF : ∃ (C : ℝ) (p : ℕ), ∀ x, |F x| ≤ C * (1 + |x|) ^ p) :
    (∀ n, Integrable (fun ω => F (G n ω s)) (P n)) ∧ Integrable (fun ω => F (G' ω s)) Q ∧
      Tendsto (fun n => ∫ ω, F (G n ω s) ∂P n) atTop (𝓝 (∫ ω, F (G' ω s) ∂Q)) := by
  choose K hK e using fun n => score_field (h n)
  obtain ⟨K', hK', e'⟩ := score_field h'
  obtain ⟨C, p, b⟩ := gF
  have := L.1 α β hα S P K hK S' Q K' hK' 1 (fun _ => v) (fun _ => 0) s (fun x => F (x 0))
    (by fun_prop) ⟨C, p, fun x => by simpa [Pi.norm_def] using b (x 0)⟩
  simpa only [e, e'] using this

/-- The first two displays at a positive fraction. -/
lemma saving_pos {ω U γ C : ℝ}
    (hs : ∀ (S : Type u) [MeasurableSpace S] (X : Ages.Diagram S), X.speed 1 - X.speed 0 ≤ 1 - ω)
    (hf : ∀ (S : Type u) [MeasurableSpace S] (X : Ages.Diagram S) (s : ℝ), 1 ≤ s →
      ∀ v : ℝ, |v| ≤ U → ∀ y : ℤ,
        let F := fun ω => X.score 0 s v y ω - s * X.speed v
        MemLp F 4 X.law ∧ (eLpNorm F 4 X.law).toReal ≤ C * s ^ (1 / 2 - γ : ℝ))
    {α : unitInterval} (hα : 0 < (α : ℝ)) : ScoreSaving.{u} α ω U γ C := by
  obtain ⟨g, hg, -⟩ := Order.speed_at.{u} hα
  refine ⟨g, hg, ?_, fun v hv S _ P _ G hG s h1 => ?_⟩
  · obtain ⟨S, _, P, _, G, hG⟩ := score_exists.{u} α 0
    obtain ⟨X, hX, -, -⟩ := Order.score_at hα hG
    rw [← SpeedBridge.score_speed_at hg X hX]
    exact hs S X
  · obtain ⟨X, hX, rfl, e⟩ := Order.score_at hα hG
    obtain ⟨m, b⟩ := hf S X s h1 v hv 0
    rw [SpeedBridge.score_speed_at hg X hX] at m b
    have e' : (fun ω => G ω s - s * g v) =ᵐ[X.law] fun ω => X.score 0 s v 0 ω - s * g v := by
      filter_upwards [e] with ω hω
      rw [hω s]
    exact ⟨(memLp_congr_ae e').2 m, by rwa [eLpNorm_congr_ae e']⟩

/-- The first two displays pass to fraction zero with the same constants. -/
lemma saving_zero (L : FractionLimits.{u}) {ω U γ C : ℝ}
    (hp : ∀ α : unitInterval, 0 < (α : ℝ) → ScoreSaving.{u} α ω U γ C) :
    ScoreSaving.{u} 0 ω U γ C := by
  obtain ⟨k, hk, -⟩ := L.2
  obtain ⟨α, -, -, -, -, -, hpos, hα, -⟩ := scores_near.{u}
  choose g hg strict norms using fun n => hp (α n) (hpos n)
  have lg (v : ℝ) : Tendsto (fun n => g n v) atTop (𝓝 (k 0 v)) := speed_limit L hα hg (hk 0) v
  refine ⟨k 0, hk 0, le_of_tendsto' ((lg 1).sub (lg 0)) strict, fun v hv S' _ Q _ G' h' s h1 => ?_⟩
  choose S mS P hP G h using fun n => score_exists.{u} (α n) v
  have h4 : ENNReal.ofReal 4 = 4 := by norm_num
  have q1 : (1 : ℝ) ≤ 4 := by norm_num
  set x := (s : ℝ) * k 0 v with hx
  have lim := score_limit_at L hα h h' s (F := fun z => |z - x| ^ (4 : ℝ))
    ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => .inr (by norm_num)) (growth q1 x)
  obtain ⟨cl, e⟩ := power q1 (score_measurable h' s) lim.2.1
  have at_n (n : ℕ) := power q1 (score_measurable (h n) s) (lim.1 n)
  have fixed : Tendsto (fun n => about (P n) 4 (fun ω => G n ω s) x) atTop
      (𝓝 (about Q 4 (fun ω => G' ω s) x)) := by
    simp only [e, fun n => (at_n n).2]
    exact lim.2.2.rpow_const (.inr (by positivity))
  have gap : Tendsto (fun n => C * (s : ℝ) ^ (1 / 2 - γ) + |s * g n v - x|) atTop
      (𝓝 (C * (s : ℝ) ^ (1 / 2 - γ))) := by
    simpa [hx] using (((lg v).const_mul (s : ℝ)).sub_const x).abs.const_add
      (C * (s : ℝ) ^ (1 / 2 - γ))
  have bound (n : ℕ) : about (P n) 4 (fun ω => G n ω s) x ≤
      C * (s : ℝ) ^ (1 / 2 - γ) + |s * g n v - x| := by
    obtain ⟨m, b⟩ := norms n v hv (S n) (P n) (G n) (h n) s h1
    rw [← h4] at m b
    exact (move q1 x m).trans (add_le_add_left b _)
  rw [h4] at cl
  refine ⟨cl, ?_⟩
  have := le_of_tendsto_of_tendsto' fixed gap bound
  rwa [about, h4] at this

/-- A smaller saving and a larger constant are weaker in the fourth moment. -/
lemma saving_mono {α : unitInterval} {ω U γ γ' C C' : ℝ} (hγ : γ' ≤ γ) (hC : C ≤ C')
    (C0 : 0 ≤ C) (h : ScoreSaving.{u} α ω U γ C) : ScoreSaving.{u} α ω U γ' C' := by
  obtain ⟨g, hg, strict, norms⟩ := h
  refine ⟨g, hg, strict, fun v hv S _ P _ G hG s h1 => ?_⟩
  obtain ⟨m, b⟩ := norms v hv S P G hG s h1
  exact ⟨m, b.trans (mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (by positivity) (C0.trans hC))⟩

end PowerUpperProof

open PowerUpperProof

/-- **T:power-upper.** One choice of ω, U, γ and C serves the three displays at every fraction in
[0,1]. -/
theorem powerUpperAll : PowerUpperTarget.{u} := by
  obtain ⟨ω, h0, h1, hs⟩ := strict_from_pay.{u} paySum
  obtain ⟨U, γ₁, C₁, hU, hγ₁, -, hC₁, hf⟩ := uniformSaving.{u}
  obtain ⟨C₂, γ₂, hC₂, hγ₂, hv⟩ := powerUpper.{u}
  refine ⟨ω, U, min γ₁ γ₂, max C₁ C₂, h0, h1, hU, lt_min hγ₁ hγ₂, lt_max_of_lt_left hC₁,
    fun α => ⟨?_, fun S _ P _ N B hm H hH t => ?_⟩⟩
  · refine saving_mono (min_le_left _ _) (le_max_left _ _) hC₁.le ?_
    have pos (β : unitInterval) (hβ : 0 < (β : ℝ)) : ScoreSaving.{u} β ω U γ₁ C₁ :=
      saving_pos hs hf hβ
    rcases (α.2.1 : (0 : ℝ) ≤ α).eq_or_lt with ha | ha
    · obtain rfl : α = 0 := Subtype.ext ha.symm
      exact saving_zero Frac.fractionLimits pos
    · exact pos α ha
  · obtain ⟨m, b⟩ := hv α S P N B hm H hH t
    refine ⟨m, b.trans ?_⟩
    have base : 1 ≤ 1 + (α : ℝ) * t :=
      le_add_of_nonneg_right (mul_nonneg α.2.1 t.coe_nonneg)
    have p0 : 0 < (1 + (α : ℝ) * t) ^ (2 * min γ₁ γ₂) :=
      Real.rpow_pos_of_pos (by linarith) _
    rw [mul_div_assoc]
    refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (hC₂.le.trans (le_max_right _ _))
    exact div_le_div_of_nonneg_left t.coe_nonneg p0
      (Real.rpow_le_rpow_of_exponent_le base (by linarith [min_le_right γ₁ γ₂]))

end TetrominoDeposition.Mix
