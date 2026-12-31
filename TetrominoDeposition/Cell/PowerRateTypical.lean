/-
Le Chen. The typical score: after a long integer time n the flat height at the origin is
rarely below v n − n^(3/5). The mean deficit is at most a constant times √(n log n), and the
deviation about the mean has the Bernstein tail. Book, Chapter 15. Statement
`Rate.TypicalScore` in Cell/PowerRateParts.lean.
-/
module

public import TetrominoDeposition.Cell.PowerRateParts
public import TetrominoDeposition.Cell.ConcentrationClosure
public import TetrominoDeposition.Cell.DeficitClosure
public import TetrominoDeposition.Cell.IncomingTilt
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal

universe u

namespace TetrominoDeposition.Cell

open Graphical

namespace Rate

/-- √((1+n) log(2+n)) is at most 8 n^(11/20). -/
lemma bias_le {n : ℕ} (hn : 1 ≤ n) : biasScale (n : Time) ≤ 8 * (n:ℝ)^((11:ℝ)/20) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have hlog : Real.log (2 + n) ≤ 30 * (n:ℝ)^((1:ℝ)/10) := by
    have a := Real.log_le_rpow_div (show (0:ℝ) ≤ 2 + n by linarith) (show (0:ℝ) < 1/10 by norm_num)
    have b : (2 + (n:ℝ))^((1:ℝ)/10) ≤ 3 * (n:ℝ)^((1:ℝ)/10) := by
      calc (2 + (n:ℝ))^((1:ℝ)/10) ≤ (3 * (n:ℝ))^((1:ℝ)/10) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 3^((1:ℝ)/10) * (n:ℝ)^((1:ℝ)/10) := Real.mul_rpow (by norm_num) h0.le
        _ ≤ 3 * (n:ℝ)^((1:ℝ)/10) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h0.le _)
            calc (3:ℝ)^((1:ℝ)/10) ≤ 3^(1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 3 := Real.rpow_one _
    calc Real.log (2 + n) ≤ (2 + (n:ℝ))^((1:ℝ)/10) / (1/10) := a
      _ ≤ 3 * (n:ℝ)^((1:ℝ)/10) / (1/10) := by gcongr
      _ = 30 * (n:ℝ)^((1:ℝ)/10) := by ring
  have hlog0 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  have e : (n:ℝ) * (n:ℝ)^((1:ℝ)/10) = ((n:ℝ)^((11:ℝ)/20))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    nth_rewrite 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add h0]
    norm_num
  change Real.sqrt ((1 + (((n:ℕ) : Time) : ℝ)) * Real.log (2 + (((n:ℕ) : Time) : ℝ))) ≤ _
  rw [NNReal.coe_natCast]
  refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
  calc (1 + (n:ℝ)) * Real.log (2 + n) ≤ (2 * n) * (30 * (n:ℝ)^((1:ℝ)/10)) :=
        mul_le_mul (by linarith) hlog hlog0 (by linarith)
    _ = 60 * ((n:ℝ) * (n:ℝ)^((1:ℝ)/10)) := by ring
    _ ≤ (8 * (n:ℝ)^((11:ℝ)/20))^2 := by rw [e, mul_pow]; nlinarith [sq_nonneg ((n:ℝ)^((11:ℝ)/20))]

/-- The exponent of the tail at half the allowance. -/
lemma tail_ge {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)^((1:ℝ)/5) / 8 ≤
      min (((n:ℝ)^((3:ℝ)/5) / 2)^2 / (1 + (n:ℝ))) ((n:ℝ)^((3:ℝ)/5) / 2) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have e : ((n:ℝ)^((3:ℝ)/5))^2 = (n:ℝ)^((1:ℝ)/5) * n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    nth_rewrite 3 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add h0]
    norm_num
  have hp : 0 < (n:ℝ)^((1:ℝ)/5) := Real.rpow_pos_of_pos h0 _
  refine le_min ?_ ?_
  · rw [div_pow, e, div_div, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  · have : (n:ℝ)^((1:ℝ)/5) ≤ (n:ℝ)^((3:ℝ)/5) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    linarith

theorem typicalScore {α : unitInterval} (hα : 0 < (α:ℝ)) : TypicalScore.{u} α := by
  obtain ⟨C,hC,hdef⟩ := scoreDeficit.{u} α hα 0 le_rfl
  have hD : 0 < (gainBound α 0)^2 := by
    have hb : 0 < gainBound α 0 := one_pos.trans_le (gainBound_ge α le_rfl)
    positivity
  have t₁ : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t₂ : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    ((t₁.eventually_ge_atTop (16*C)).and (t₂.eventually_ge_atTop (128 * (gainBound α 0)^2))))
  refine ⟨n₀,fun Ω _ P _ N B hc n hn => ?_⟩
  obtain ⟨h1,ha,hb⟩ := hn₀ n hn
  have hr1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hr0 : (0:ℝ) < n := by linarith
  have hd := ((hdef Ω P N B hc 0 (by simp) 0 (n : Time)).2).2
  have ht := (scoreConcentration.{u} α hα 0 le_rfl Ω P N B hc 0 (by simp) 0 (n : Time)).2
    ((n:ℝ)^((3:ℝ)/5) / 2) (by positivity)
  dsimp only at hd ht
  rw [NNReal.coe_natCast] at hd ht
  -- the mean deficit is below half the allowance
  have half : C * biasScale (n : Time) ≤ (n:ℝ)^((3:ℝ)/5) / 2 := by
    have e : (n:ℝ)^((3:ℝ)/5) = (n:ℝ)^((1:ℝ)/20) * (n:ℝ)^((11:ℝ)/20) := by
      rw [← Real.rpow_add hr0]; norm_num
    have hp : 0 < (n:ℝ)^((11:ℝ)/20) := Real.rpow_pos_of_pos hr0 _
    calc C * biasScale (n : Time) ≤ C * (8 * (n:ℝ)^((11:ℝ)/20)) :=
          mul_le_mul_of_nonneg_left (bias_le h1) hC.le
      _ = 16 * C * (n:ℝ)^((11:ℝ)/20) / 2 := by ring
      _ ≤ (n:ℝ)^((1:ℝ)/20) * (n:ℝ)^((11:ℝ)/20) / 2 := by gcongr
      _ = _ := by rw [e]
  -- the tail of the deviation
  have small : 2 * Real.exp (-(min (((n:ℝ)^((3:ℝ)/5) / 2)^2 / (1 + (n:ℝ)))
      ((n:ℝ)^((3:ℝ)/5) / 2)) / (4 * (gainBound α 0)^2)) ≤ 1/8 := by
    have g : 4 ≤ min (((n:ℝ)^((3:ℝ)/5) / 2)^2 / (1 + (n:ℝ))) ((n:ℝ)^((3:ℝ)/5) / 2) /
        (4 * (gainBound α 0)^2) := by
      rw [le_div_iff₀ (by positivity)]
      have := tail_ge h1
      linarith
    have g₂ : (2:ℝ)^4 ≤ Real.exp 4 := by
      have e₁ : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      have e₂ : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
      rw [e₁]; gcongr
    have g₃ : Real.exp (-4) ≤ 1/16 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [neg_div]
    have := Real.exp_le_exp.2 (neg_le_neg g)
    linarith
  refine (measure_mono_ae ?_).trans ((ofReal_measureReal (measure_ne_top P _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (ht.trans small)))
  filter_upwards [search_event hc.1] with ω hω hmem
  have e : flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (n : Time) 0 =
      scoreFromZero N (marks ∘ B) .output 0 0 (n : Time) ω := by
    have a := affine_height hω.1 (marks (B ω)) (n : Time) 0 0
    simp only [Int.cast_zero, mul_zero, sub_zero] at a
    exact a
  have hmem' : flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (n : Time) 0 <
    velocity P N (marks ∘ B) 0 * n - (n:ℝ)^((3:ℝ)/5) := hmem
  rw [e] at hmem'
  change (n:ℝ)^((3:ℝ)/5) / 2 ≤ |scoreFromZero N (marks ∘ B) .output 0 0 (n : Time) ω -
    ∫ ω, scoreFromZero N (marks ∘ B) .output 0 0 (n : Time) ω ∂P|
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith

end Rate

end TetrominoDeposition.Cell
