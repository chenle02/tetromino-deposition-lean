/-
Le Chen. Continuity through zero and short durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyDuration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma fluct_zero (X : Diagram Ω) (u : ℝ) : X.fluct 0 u = 0 := by
  calc
    _ = ∫ ω, X.d * raw X 0 u ω ∂X.law := by
      apply integral_congr_ae
      filter_upwards [search_event X.clocks.1] with ω hw
      rw [centered, avg_zero, sub_zero, abs_of_nonneg (mul_nonneg X.d_pos.le
        (show 0 ≤ raw X 0 u ω from lineScore_nonneg hw.1 hw.2))]
    _ = 0 := by
      rw [integral_const_mul, show (∫ ω, raw X 0 u ω ∂X.law) = 0 from avg_zero X u, mul_zero]

lemma fluct_cont (X : Diagram Ω) (hu : |u / X.d| ≤ D) :
    ContinuousOn (fun p => X.fluct p u) (Ici 0) := by
  let K := 2 * gainBound X.α D / X.d
  have hb := gainBound_ge X.α ((abs_nonneg _).trans hu)
  have hk : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hb)) X.d_pos.le
  suffices LipschitzOnWith K.toNNReal (fun p => X.fluct p u) (Ici 0) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hk]
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact duration_bound X hu ht h
  · rw [abs_sub_comm, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr h)]
    exact duration_bound X hu hs h

lemma short_fluct (X : Diagram Ω) (hu : |u / X.d| ≤ D) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    X.fluct p u ≤ 2 * gainBound X.α D / X.d * Real.sqrt p := by
  have he := duration_bound X hu le_rfl hp
  rw [fluct_zero, sub_zero, sub_zero] at he
  have hd := gainBound_ge X.α ((abs_nonneg _).trans hu)
  have h : p ≤ Real.sqrt p := by
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  exact ((le_abs_self _).trans he).trans (mul_le_mul_of_nonneg_left h
    (div_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hd)) X.d_pos.le))

end TetrominoDeposition.Ages.ScoreSupply
