/-
Le Chen. Place the two short intervals and bound the enlarged slack. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {S : Scales} {v : ℝ → ℝ} {T A B C e : ℝ}

lemma slack (hc : 1 ≤ C) (hT : 1 ≤ T) (ha : 1 ≤ A) (he : 2*C ≤ T^(e/2))
    (hr : T^e*A ≤ B*C) : T^(e/2) + 2*(B/4) ≤ B := by
  have hp := zero_lt_one.trans_le hT
  have h := (le_mul_of_one_le_right (Real.rpow_nonneg hp.le _) ha).trans hr
  have hs := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hp.le (e/2))
  rw [← Real.rpow_add hp,show e/2+e/2 = e by ring] at hs
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hc)
  linarith only [hs,h]

lemma window (hp : S.Physical v) {κ θ : ℝ} (hk : κ ∈ Ioo (0:ℝ) (1/2)) (hθ : 0 < θ) :
    ∀ᶠ T : ℝ in atTop,
      let r := T^(1-κ)
      let s := T^(1-κ/2)
      let e := κ/2*S.a
      1 ≤ T ∧ 1 ≤ S.B r ∧ 0 < S.B s ∧ S.W r ≤ T^(2:ℝ) ∧
        T^(1-θ) ≤ 0.02*T ∧ T^e*S.B r ≤ S.B s*S.R ∧
        T^(e/2) + 2*(S.B s/4) ≤ S.B s := by
  have hκ := tendsto_rpow_atTop (by linarith only [hk.2] : 0 < 1-κ)
  have he := mul_pos (half_pos hk.1) hp.a_pos
  filter_upwards [eventually_ge_atTop S.t₀,eventually_ge_atTop (S.W S.t₀),
    hκ.eventually (eventually_ge_atTop S.t₀),hκ.eventually (grows hp),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 50),
    (tendsto_rpow_atTop (half_pos he)).eventually (eventually_ge_atTop (2*S.R))]
    with T hT hW ht ha h₁ h₂
  have hm := hp.t₀_ge.trans hT
  have h₀ := zero_lt_one.trans_le hm
  have hr := ratio hp hm hk.1 ht
  refine ⟨hm,ha,hp.pos _ (Real.rpow_pos_of_pos h₀ _),fits_power hp hT hW hk.1,?_,hr,
    slack hp.R_ge hm ha h₂ hr⟩
  rw [Real.rpow_sub h₀,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos h₀ _)]
  linarith only [mul_le_mul_of_nonneg_left h₁ h₀.le]

end Rally

end TetrominoDeposition.Shells.Selected
