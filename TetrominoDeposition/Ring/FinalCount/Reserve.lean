/-
Le Chen. Integer length of the final block at prescribed time fraction.
-/
module

public import TetrominoDeposition.Ring.FinalCount.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.Ring.FinalCount

open Graphical

/-- One cutoff works for all T at least one, including equality
in the original time test. -/
lemma reserve {ε a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (haε : a ≤ ε) :
    ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ T : ℝ, 1 ≤ T →
      ∀ n : ℕ, ε*T ≤ (n:ℝ) / L →
        ∃ j m : ℕ, j + m = n ∧
          a/2 ≤ ((m:ℝ)/L)/T ∧ ((m:ℝ)/L)/T ≤ a ∧ (m:ℝ)/L ≤ T := by
  obtain ⟨L₁, hl⟩ := exists_nat_ge (2 / a)
  refine ⟨L₁, ?_⟩
  intro L _ hL T ht n hn
  have hpos : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have ht' : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have hl' : 2 / a ≤ (L:ℝ) := hl.trans (by exact_mod_cast hL)
  have h₂ : 2 ≤ a*T*L := by
    have h := (div_le_iff₀ ha).mp hl'
    nlinarith only [h, mul_nonneg (show 0 ≤ (L:ℝ)*a by positivity) (sub_nonneg.mpr ht)]
  let m := ⌊a*T*L⌋₊
  have hu : (m:ℝ) ≤ a*T*L := Nat.floor_le (by positivity)
  have hd : a*T*L < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := by
    have h : (m:ℝ) ≤ n := hu.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right haε ht'.le) hpos.le).trans ((le_div_iff₀ hpos).mp hn))
    exact_mod_cast h
  refine ⟨n-m, m, Nat.sub_add_cancel hmn, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ ht', le_div_iff₀ hpos]
    linarith only [hd, h₂]
  · exact (div_le_iff₀ ht').mpr ((div_le_iff₀ hpos).mpr hu)
  · exact ((div_le_iff₀ hpos).mpr hu).trans (mul_le_of_le_one_left ht'.le ha₁)

lemma absorb {L : ℕ} [NeZero L] {T A k D r : ℝ} (hT : 0 ≤ T)
    (hA : 0 < A) (he : A^2 = (L:ℝ)) (hD : 0 < D)
    (hr : r ≤ T) (hn : Real.sqrt T / L ≤ k / (4*D)) :
    2 * (D * Real.sqrt (r/L)) ≤ (k/2)*A := by
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hu := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hr hl.le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hD.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Real.sqrt_div hT, ← he, Real.sqrt_sq hA.le]
  rw [← he, div_le_div_iff₀ (by positivity) (by positivity)] at hn
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hA]
  linarith only [hn]

end TetrominoDeposition.Ring.FinalCount
