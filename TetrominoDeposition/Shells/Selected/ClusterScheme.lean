/-
Le Chen. Choose both mesh scales before the duration and the priced list. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterPieceCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster

variable {θ κ δ c d : ℝ}

lemma scheme (hθ : 0 < θ) (hk : 2*θ < κ) (he : 2*θ < δ)
    (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, ∃ (N n : ℕ) (r : ℝ), Scheme T θ κ δ c d N n r := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (half_pos hθ)).eventually (eventually_ge_atTop (2/c^2)),
    (tendsto_rpow_atTop (sub_pos.mpr hk)).eventually (eventually_ge_atTop 5),
    (tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_ge_atTop (5/d))]
    with T ht h₂ hc' hk' he'
  obtain ⟨N,n,hn,hN,hcnt,hl,hu⟩ := counts h₂
  obtain ⟨r,hr,hf,hratio,hfit⟩ := fill ht hn hN
  rw [← Real.rpow_two (T^θ),← Real.rpow_mul ht.le,mul_comm θ] at hu
  have h₂θ := Real.rpow_pos_of_pos ht (2*θ)
  refine ⟨N,n,r,hn,hr,hf,hfit,?_,?_,?_,hcnt⟩
  · rw [Real.rpow_sub ht] at hk'
    have h := hu.trans ((le_div_iff₀ h₂θ).mp hk')
    rw [← hratio,div_le_iff₀ hr] at h
    rw [Real.rpow_sub ht,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos ht _),mul_comm r]
    exact h
  · rw [Real.rpow_sub ht,div_le_div_iff₀ hd h₂θ] at he'
    rw [hratio,Real.rpow_neg ht.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht _)]
    exact hu.trans he'
  · have hp := Real.rpow_pos_of_pos ht (θ/2)
    have hj := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hc)).mp hc')
      (Nat.cast_nonneg (α := ℝ) n)
    rw [show T^θ = T^(θ/2)*T^(θ/2) by rw [← Real.rpow_add ht]; congr 1; ring] at hl
    apply le_of_mul_le_mul_left _ hp
    linarith only [hl,hj]

end Cluster

end TetrominoDeposition.Shells.Selected
