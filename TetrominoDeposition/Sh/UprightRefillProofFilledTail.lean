/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Regular radii. Adapted from Sh.Refill.FilledTail
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillTarget
public import TetrominoDeposition.Shells.Variables.Counting
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  {A n ρ J e : ℝ}

def slope (ρ : ℝ) : ℝ := ((1-ρ/4)-(1-ρ/2))/Real.log 2

lemma filled_rate (hρ : ρ ∈ Ioo 0 (1/2)) (hj : 0 < J) (he : 0 < e) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∀ n : ℝ, 1 ≤ n →
      Real.exp ((1-A*(e/40))*(scales ρ n).card) ≤ K*n^(-J) := by
  have hm : 0 < slope ρ := div_pos (by linarith [hρ.1]) (Real.log_pos one_lt_two)
  refine ⟨(1+J/slope ρ)/(e/40),Real.exp (J/slope ρ),by positivity,by positivity,fun n hn => ?_⟩
  rw [div_mul_cancel₀ _ (by positivity),Real.rpow_def_of_pos (zero_lt_one.trans_le hn),
    ← Real.exp_add,Real.exp_le_exp]
  have hi : slope ρ * Real.log n - 1 ≤ ((scales ρ n).card:ℝ) :=
    Variables.indices_size (d := 1-ρ/2) (e := 1-ρ/4)
      (by linarith [hρ.2]) (by linarith [hρ.1]) hn
  rw [show 1-(1+J/slope ρ) = -(J/slope ρ) by ring]
  refine (mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr (by positivity))).trans_eq ?_
  have h0 := hm.ne'
  field_simp
  ring

end TetrominoDeposition.Sh.Upright.Refill
