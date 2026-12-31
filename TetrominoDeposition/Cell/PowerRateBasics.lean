/-
Le Chen. The first assertions of L:power-rate and the lower bound of E:power-cost: the rate is
the rate of the gain probabilities of one clock space, the gain probabilities do not depend on
the clock space, and the concentration of the score about its mean gives the quadratic lower
bound. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateGains
public import TetrominoDeposition.Cell.ConcentrationClosure
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

universe v

namespace Rate

variable {Ω Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : unitInterval}
  {N : Ω → Counts} {B : Ω → Bits} {M : Ω' → Counts} {A : Ω' → Bits}

/-- The gain probabilities depend only on the fraction. -/
lemma gain_same (h : MarkedClocks α P N B) (g : MarkedClocks α Q M A) (b : ℝ) (m : ℕ) :
    gainProb P N B b m = gainProb Q M A b m := by
  have hl : IdentDistrib (fun ω => (N ω, marks (B ω))) (fun ω => (M ω, marks (A ω))) P Q :=
    (input_law h g).comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))
  have e := (hl.comp scores_meas).comp (observe_meas .output 0 (m : Time) 0).fst
  rw [gain_eq h, gain_eq g, ← SpatialTest.velocity_same h g]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (velocity P N (marks ∘ B) 0 + b) * m := ⟨_, rfl⟩
  rw [← hc]
  have e₁ : P.real {ω | c ≤ scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω} =
      P.real {ω | c ≤ (observe .output 0 (m : Time) 0 (readScores (N ω, marks (B ω)))).1} := by
    refine measureReal_congr ?_
    filter_upwards [search_event h.1] with ω hω
    rw [scores_eq hω.1 hω.2]
    rfl
  have e₂ : Q.real {ω | c ≤ scoreFromZero M (marks ∘ A) .output 0 0 (m : Time) ω} =
      Q.real {ω | c ≤ (observe .output 0 (m : Time) 0 (readScores (M ω, marks (A ω)))).1} := by
    refine measureReal_congr ?_
    filter_upwards [search_event g.1] with ω hω
    rw [scores_eq hω.1 hω.2]
    rfl
  rw [e₁, e₂, measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal (e.measure_mem_eq (measurableSet_Ici (a := c)))

/-- The quadratic tail of a gain at most one. -/
lemma gain_tail (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    gainProb P N B b m ≤ 2 * Real.exp (-(b ^ 2 * m / (8 * (gainBound α 0) ^ 2))) := by
  have hD : 0 < gainBound α 0 := zero_lt_one.trans_le (gainBound_ge α le_rfl)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨-, tail⟩ := scoreConcentration α hα 0 le_rfl Ω P N B h 0 (by simp) 0 (m : Time)
  have t := tail (b * m) (by positivity)
  dsimp only at t
  rw [NNReal.coe_natCast] at t
  have mean := mean_below_speed (cell_inputs h) .output 0 0 (m : Time)
  rw [NNReal.coe_natCast] at mean
  rw [gain_eq h]
  have inc : {ω | (velocity P N (marks ∘ B) 0 + b) * (m : ℝ) ≤
      scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω} ⊆
      {ω | b * (m : ℝ) ≤ |scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω -
        ∫ ω, scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω ∂P|} := by
    intro ω hω
    have hω' : (lineSpeed P N (marks ∘ B) .output 0 + b) * (m : ℝ) ≤
        scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω := hω
    rw [add_mul] at hω'
    rw [mem_ofPred_eq]
    exact le_trans (by linarith only [hω', mean]) (le_abs_self _)
  refine (measureReal_mono inc (measure_ne_top _ _)).trans (t.trans ?_)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [neg_div, neg_le_neg_iff, show b ^ 2 * (m : ℝ) / (8 * gainBound α 0 ^ 2) =
      (b ^ 2 * m / 2) / (4 * gainBound α 0 ^ 2) by ring]
    refine div_le_div_of_nonneg_right (le_min ?_ ?_) (by positivity)
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg b) (mul_nonneg (by linarith : (0 : ℝ) ≤ m)
        (by linarith : (0 : ℝ) ≤ m - 1))]
    · nlinarith [mul_nonneg (mul_nonneg hb.le (by linarith : (0 : ℝ) ≤ 1 - b))
        (by linarith : (0 : ℝ) ≤ m)]

end Rate

open Rate

/-- The first assertions of L:power-rate with the lower bound of E:power-cost. -/
theorem rateBasicsSupply : RateBasicsSupply.{v} := by
  intro α hα
  obtain ⟨S, mS, Q, hQ, M, A, g⟩ := bits_exist.{v} α
  have G : Rate.Gains (fun b m => gainProb Q M A b m) := gains g
  have hD : 0 < gainBound α 0 := zero_lt_one.trans_le (gainBound_ge α le_rfl)
  refine ⟨rateOf (fun b m => gainProb Q M A b m), ?_, G.rate_zero,
    fun x _ y _ hxy => G.rate_mono hxy, G.rate_convex.subset (subset_univ _) (convex_Ici 0),
    1 / (8 * gainBound α 0 ^ 2), by positivity, ?_⟩
  · intro Ω _ P _ N B h b hb
    have e : ∀ m, gainProb P N B b m = gainProb Q M A b m := fun m => gain_same h g b m
    have ec : (fun m : ℕ => Rate.cost P N B b m) =
        fun m => costOf (fun b m => gainProb Q M A b m) b m := by
      funext m
      simp only [Rate.cost, costOf, e]
    refine ⟨fun m hm => (e m).symm ▸ G.pos b m hm, ?_, ?_⟩
    · rw [ec]
      exact (G.limit b).1
    · rw [ec]
      exact (G.limit b).2
  · intro b hb hb1
    have lim := (G.limit b).2
    have l2 : Tendsto (fun m : ℕ => Real.log 2 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have l3 := lim.add l2
    rw [add_zero] at l3
    refine ge_of_tendsto l3 (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hp := G.pos b m hm
    have ht := gain_tail g hα hb hb1 hm
    have hl := Real.log_le_log hp ht
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hl
    simp only [costOf]
    rw [show -(Real.log (gainProb Q M A b m) / m) + Real.log 2 / m =
      (Real.log 2 - Real.log (gainProb Q M A b m)) / m by ring, le_div_iff₀ hmr]
    have e : 1 / (8 * gainBound α 0 ^ 2) * b ^ 2 * m = b ^ 2 * m / (8 * gainBound α 0 ^ 2) := by
      ring
    linarith

end TetrominoDeposition.Cell
