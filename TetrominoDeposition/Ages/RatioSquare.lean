/-
Le Chen. The fourth root gain from packing many independent pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RatioLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

lemma ratio_square {V W : ℝ} (hD : 2 ≤ D) (hK : 0 < K) (hm : 1 ≤ m)
    (ht : 0 < t) (hB : 0 < B) (hl : D^2*m*t ≤ l) (hn : (n:ℝ) ≤ l/(m*t))
    (hv : V ≤ (K*m*B)^2) (hw : W ≤ (K*m*B)^2) :
    Real.sqrt (n*V+W) ≤ 2*K/D*(l/t)*B := by
  have hd := zero_lt_two.trans_le hD
  have hm' := zero_lt_one.trans_le hm
  have hl' := lt_of_lt_of_le (by positivity) hl
  let q := l/(m*t)
  have hq : D^2 ≤ q := (le_div_iff₀ (by positivity)).mpr (by rwa [← mul_assoc])
  have hq' := (one_le_pow₀ (one_le_two.trans hD) (n := 2)).trans hq
  have hq₀ := zero_lt_one.trans_le hq'
  have hs : Real.sqrt ((n:ℝ)+1) ≤ 2*q/D := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity)]
    change (n:ℝ) ≤ q at hn
    refine (mul_le_mul (show (n:ℝ)+1 ≤ 2*q by linarith only [hn,hq']) hq
      (sq_nonneg _) (by positivity)).trans ?_
    linarith only [sq_nonneg q]
  calc
    _ ≤ Real.sqrt (((n:ℝ)+1)*(K*m*B)^2) := by
      rw [add_mul,one_mul]
      exact Real.sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)) hw)
    _ = Real.sqrt ((n:ℝ)+1)*(K*m*B) := by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    _ ≤ 2*q/D*(K*m*B) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by unfold q; field_simp

end Diagram

end TetrominoDeposition.Ages
