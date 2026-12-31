/-
Le Chen. A level selected by repeated squaring. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales Shape)

/-- If the desired comparison fails at each step then the normalized
values are bounded by the successive squares of 1/2. -/
lemma scale_drop {δ A : ℝ} {n : ℕ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (ha : A < Real.log 2 * (2:ℝ)^n) (p : ℕ → ℝ)
    (hp : ∀ i ≤ n, Real.exp (-A) ≤ p i) (h₀ : p 0 ≤ δ/20000) :
    ∃ i < n, 10000 * p i ^ 2 ≤ δ * p (i+1) := by
  let g := fun i : ℕ => Real.exp (-(Real.log 2 * (2:ℝ)^i))
  have hg : g 0 = 1/2 := by
    unfold g
    rw [pow_zero,mul_one,Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have hs (i : ℕ) : g (i+1) = g i ^ 2 := by
    unfold g
    rw [sq (Real.exp _),← Real.exp_add,pow_succ]
    congr 1
    ring
  by_contra hbad
  have h (i : ℕ) (hi : i ≤ n) : p i ≤ δ/10000 * g i := by
    induction i with
    | zero =>
      rw [hg]
      linarith only [h₀]
    | succ i ih =>
      have hi' : i < n := hi
      have hp' := (Real.exp_pos _).le.trans (hp i hi'.le)
      apply le_of_mul_le_mul_left _ hd
      calc
        δ * p (i+1) ≤ 10000 * p i ^ 2 :=
          (lt_of_not_ge (fun he => hbad ⟨i,hi',he⟩)).le
        _ ≤ 10000 * (δ/10000 * g i)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' (ih hi'.le) 2) (by norm_num)
        _ = δ * (δ/10000 * g (i+1)) := by rw [hs]; ring
  have hlast : g n < Real.exp (-A) := Real.exp_lt_exp.mpr (neg_lt_neg ha)
  exact hlast.not_ge ((hp n le_rfl).trans ((h n le_rfl).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [hd']))))

end TetrominoDeposition.Shells.Common
