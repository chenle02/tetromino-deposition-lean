/-
Le Chen. A uniform exponential time bound for the flat record levels. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Envelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {c C R t₀ : ℝ}

private lemma gap_hits_log (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, Real.log (2+t)^2 ≤ c*t^((1:ℝ)/16) := by
  have he := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1/16)).bound (by positivity : 0 < c/4)
  filter_upwards [he,eventually_ge_atTop (2:ℝ)] with t h ht
  have ht' : 0 < t := zero_lt_two.trans_le ht
  rw [Real.rpow_natCast,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)] at h
  have hle : 2+t ≤ t^2 := by nlinarith only [ht]
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow,Nat.cast_ofNat] at hlog
  have hpos : 0 ≤ Real.log (2+t) := Real.log_nonneg (by linarith only [ht])
  linarith only [pow_le_pow_left₀ hpos hlog 2,h]

private lemma gap_hits_power {t : ℝ} (ht : 1 ≤ t)
    (hl : Real.log (2+t)^2 ≤ c*t^((1:ℝ)/16)) :
    t^((1:ℝ)/16) ≤ c*t^((1:ℝ)/4)/Real.log (2+t)^2/t^((1:ℝ)/8) := by
  have ht' := zero_lt_one.trans_le ht
  have hg : 0 < Real.log (2+t) := Real.log_pos (by linarith only [ht])
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht' _),le_div_iff₀ (pow_pos hg _)]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_
  rw [← Real.rpow_add ht',mul_left_comm,← Real.rpow_add ht',
    show (1:ℝ)/16+1/8+1/16 = 1/4 by ring]

lemma gap_hits_growth (hC : 0 < C) (hc : 0 < c) (ht₀ : 1 ≤ t₀) (hR : 1 < R) :
    ∃ M : ℝ, 1 < M ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      X.InitialGrowth c t₀ → ∀ i : ℕ, (2+C)*R^i ≤
        (1+X.fluct (M^(i+1)) 0)/(M^(i+1))^((1:ℝ)/8) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (gap_hits_log hc)
  have hex : ∀ᶠ M : ℝ in atTop, 1 < M ∧ m ≤ M ∧ t₀ ≤ M ∧ max (2+C) R ≤ M^((1:ℝ)/16) :=
    (eventually_gt_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually (eventually_ge_atTop _))))
  obtain ⟨M,hM,h₀,h₁,h₂⟩ := hex.exists
  refine ⟨M,hM,?_⟩
  intro Ω _ X hg i
  have ht : M ≤ M^(i+1) := le_self_pow₀ hM.le (Nat.succ_ne_zero i)
  have ht' := ht₀.trans (h₁.trans ht)
  have hle : (2+C)*R^i ≤ (M^(i+1))^((1:ℝ)/16) := by
    rw [← Real.rpow_pow_comm (zero_le_one.trans hM.le),pow_succ']
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
    exact mul_le_mul h₃ (pow_le_pow_left₀ (zero_le_one.trans hR.le) h₄ i)
      (pow_nonneg (zero_le_one.trans hR.le) _) ((by positivity : 0 ≤ 2+C).trans h₃)
  refine (hle.trans (gap_hits_power ht' (hm _ (h₀.trans ht)))).trans ?_
  exact div_le_div_of_nonneg_right
    ((hg _ (h₁.trans ht)).trans (le_add_of_nonneg_left zero_le_one))
    (Real.rpow_nonneg (zero_le_one.trans ht') _)

end TetrominoDeposition.Ages.Diagram
