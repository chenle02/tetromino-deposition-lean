/-
Le Chen. Counting and deviation with a common exception allowance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.FiniteBound
public import TetrominoDeposition.Shells.Diameter.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

lemma Frame.Ready.grid_bounds (hF : F.Ready) (hM : 3 ≤ M) (hJ : 1 ≤ J)
    (hg : F.G = M^(J+4)) (ht : F.size ≤ M^2) :
    (F.tests.card:ℝ) ≤ M^(budget J) ∧ (F.boxes.card:ℝ) ≤ M^(budget J) := by
  have hM' : 1 ≤ M := by linarith only [hM]
  have hM₀ := zero_lt_one.trans_le hM'
  constructor
  · refine hF.size_le.trans (ht.trans ?_)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hM' (budget_ge hJ)
  · refine (grid_card hF.G_ge).trans ?_
    rw [hg]
    refine (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hM₀.le _)).trans_eq ?_
    nth_rw 1 [← Real.rpow_one M]
    rw [← Real.rpow_add hM₀]
    unfold budget
    congr 1
    ring

lemma Frame.Ready.deviation_le (hF : F.Ready) (hN : 0 < N)
    {x y ε : ℝ} (ht : y*F.size ≤ x^2)
    (hh : ∀ z : ℝ, y ≤ 2*(N:ℝ)^2*z → (N:ℝ)*Real.exp (-z) ≤ ε) :
    F.deviation N x ≤ ε := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hp := mul_pos zero_lt_two (pow_pos hn 2)
  refine hh _ ?_
  rw [mul_comm (2*(N:ℝ)^2) F.size,← div_div, mul_div_cancel₀ _ hp.ne']
  exact (le_div_iff₀ hF.size_pos).mpr ht

end TetrominoDeposition.Shells.Diameter
