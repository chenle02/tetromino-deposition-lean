/-
Le Chen. Counting candidate score levels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales Shape)

variable {A D m : ℝ}

private lemma scale_power_growth (L : ℝ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, L * (n:ℝ)^2 < Real.log 2 * (2:ℝ)^n := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hp hL))] with n hn
  have he : (n:ℝ)^2 / (2:ℝ)^n < Real.log 2 / L := hn
  have hh := (div_lt_div_iff₀ (by positivity : (0:ℝ) < 2^n) hL).mp he
  rw [mul_comm L]
  exact hh

/-- At a spacing m, the affordable number of levels is of order √k.
Repeated squaring over that many levels exceeds any linear exponent. -/
lemma scale_steps (ha : 0 < A) (hd : 0 < D) (hm : 0 < m) (L : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, L + n*m ≤ Real.sqrt ((k:ℝ)/D) ∧
      A*k < Real.log 2 * (2:ℝ)^n := by
  have ht : Tendsto (fun k : ℕ => Real.sqrt ((k:ℝ)/D)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hd)
  have hm' : 0 < 2*m := by positivity
  have hn := tendsto_nat_floor_atTop.comp (ht.atTop_div_const hm')
  have hg := scale_power_growth (A*D*(4*m)^2) (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (2*L)),
    hn.eventually (eventually_ge_atTop 1),hn.eventually hg] with k hL h₁ h₂
  let t := Real.sqrt ((k:ℝ)/D)
  let n := ⌊t/(2*m)⌋₊
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have h₁' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr h₁
  have h₃ : t ≤ 4*m*n := by
    have hh : t < ((n:ℝ)+1)*(2*m) :=
      (div_lt_iff₀ hm').mp (Nat.lt_floor_add_one _)
    linarith only [hh,mul_le_mul_of_nonneg_right h₁' hm.le]
  change A*D*(4*m)^2*(n:ℝ)^2 < Real.log 2 * (2:ℝ)^n at h₂
  refine ⟨n,?_,lt_of_le_of_lt ?_ h₂⟩
  · have hh : (n:ℝ)*(2*m) ≤ t :=
      (le_div_iff₀ hm').mp (Nat.floor_le (div_nonneg ht₀ hm'.le))
    change 2*L ≤ t at hL
    linarith only [hh,hL]
  have h₄ := pow_le_pow_left₀ ht₀ h₃ 2
  have he : D*t^2 = (k:ℝ) := by
    unfold t
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hd.ne']
  calc
    A*k = (A*D)*t^2 := by rw [mul_assoc,he]
    _ ≤ A*D*(4*m*n)^2 := mul_le_mul_of_nonneg_left h₄ (mul_pos ha hd).le
    _ = A*D*(4*m)^2*(n:ℝ)^2 := by ring

end TetrominoDeposition.Shells.Common
