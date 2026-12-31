/-
Le Chen. Choose one block count and one rescaled moment parameter for every large
duration. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Fixed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Variables (Scales)

lemma deficit_scale {S : Scales} {v : ℝ → ℝ} (hs : S.Physical v)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (C : ℝ) :
    ∃ m : ℕ, ∃ θ : ℝ, 1 ≤ m ∧ 0 < θ ∧ C ≤ m*(c^2*θ^2/64) ∧
      ∀ t : ℝ, S.t₀ ≤ t → θ/S.B t ≤ τ/S.B (m*t) := by
  have hR := zero_lt_one.trans_le hs.R_ge
  let u := τ/S.R
  have hu : 0 < u := div_pos hτ hR
  have he : 0 < 1-S.b*2 := by linarith only [hs.b_lt]
  have hp := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m,hm,hl⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hp.eventually (eventually_ge_atTop (C/(c^2*u^2/64))))).exists
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hb := Real.rpow_pos_of_pos hm₀ S.b
  refine ⟨m,u/(m:ℝ)^S.b,hm,div_pos hu hb,?_,?_⟩
  · change C/(c^2*u^2/64) ≤ (m:ℝ)^(1-S.b*2) at hl
    refine ((div_le_iff₀ (by positivity)).mp hl).trans_eq ?_
    rw [Real.rpow_sub hm₀,Real.rpow_one,Real.rpow_mul hm₀.le,Real.rpow_two]
    ring
  · intro t ht
    have ht₀ := zero_lt_one.trans_le (hs.t₀_ge.trans ht)
    have hs' := le_mul_of_one_le_left ht₀.le hm'
    have hB := hs.pos t ht₀
    have hd := (hs.ratios t (m*t) ht hs').2.1
    rw [mul_div_cancel_right₀ _ ht₀.ne'] at hd
    rw [div_le_div_iff₀ hB (hs.pos _ (ht₀.trans_le hs'))]
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ hB).mp hd) (div_pos hu hb).le).trans_eq ?_
    rw [← mul_assoc]
    unfold u
    field_simp

end TetrominoDeposition.Shells.Selected
