/-
Le Chen. The number of levels and the geometric decay of the logarithmic bound. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Balance.Target
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Ring.Balance

/-- With x = √ρ, the budget mρ² is at most 2x⁷. -/
lemma log_budget {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, ∀ J : ℕ, c*x ≤ J →
      (3/4 : ℝ)^J * (Real.log 2 + C*(2*x^7)) < Real.log 4 := by
  let b := -(Real.log (3/4) * c)
  have hb : 0 < b := neg_pos.mpr (mul_neg_of_neg_of_pos
    (Real.log_neg (by norm_num) (by norm_num)) hc)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7:ℕ) b hb).mul_const
    (Real.log 2 + 2*C)
  rw [zero_mul] at ht
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), ht.eventually
    (gt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 4)))] with x hx ht'
  intro J hJ
  have hp : (3/4:ℝ)^J ≤ Real.exp (-b*x) := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < (3/4:ℝ)^J), Real.log_pow, Real.exp_le_exp]
    unfold b
    linarith only [mul_le_mul_of_nonpos_right hJ
      (Real.log_neg (by norm_num : (0:ℝ) < 3/4) (by norm_num)).le]
  have hx' : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ Real.exp (-b*x) * (Real.log 2 + C*(2*x^7)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ Real.exp (-b*x) * (x^7 * (Real.log 2 + 2*C)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [le_mul_of_one_le_left h2.le (one_le_pow₀ hx (n:=7))]
    _ = x ^ ((7:ℕ):ℝ) * Real.exp (-b*x) * (Real.log 2 + 2*C) := by
      rw [Real.rpow_natCast]; ring
    _ < _ := ht'

lemma level_fit {δ K C : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, ∀ A w m ρ : ℝ, 0 < A → 0 < w → 0 < m →
      x^2 = ρ → x ≤ m*w/A → m ≤ 2*ρ*x →
      let J := ⌊δ * m * w / (2 * ((2*K+1) * A))⌋₊
      δ / (4*(2*K+1)) * x ≤ J ∧
      (J : ℝ) * ((2*K+1)*A) ≤ δ*m*w/2 ∧
      (3/4 : ℝ)^J * (Real.log 2 + C*m*ρ^2) < Real.log 4 := by
  have hk : 0 < K := by linarith
  let c := δ / (4*(2*K+1))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop (1/c), log_budget hc hC] with x hx hlog
  intro A w m ρ hA hw hm he hl hu
  let y := δ * m * w / (2 * ((2*K+1) * A))
  have hy : 2*(c*x) ≤ y := by
    calc
      _ ≤ 2*(c*(m*w/A)) := by gcongr
      _ = y := by unfold c y; field_simp; ring
  have hj : c*x ≤ (⌊y⌋₊ : ℝ) := by
    linarith only [hy, Nat.lt_floor_add_one y, (div_le_iff₀ hc).mp hx]
  refine ⟨hj, ?_, ?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 2*((2*K+1)*A))).mp
      (Nat.floor_le (by unfold y; positivity : 0 ≤ y))
    change (⌊y⌋₊:ℝ) * ((2*K+1)*A) ≤ _
    linarith only [h]
  · refine lt_of_le_of_lt ?_ (hlog _ hj)
    have hz : m * ρ^2 ≤ 2*x^7 := by
      refine (mul_le_mul_of_nonneg_right hu (sq_nonneg ρ)).trans_eq ?_
      rw [← he]; ring
    rw [mul_assoc C m]
    gcongr

end TetrominoDeposition.Ring.Balance
