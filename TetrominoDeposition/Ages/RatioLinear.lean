/-
Le Chen. A first linear comparison of the flat envelopes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RatioShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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

lemma ratio_linear (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (ha : 0 < a) (hK : 0 < K) (hf : X.FlatThrough K) (t T : ℝ) (ht : 1 ≤ t)
    (htT : t ≤ T) :
    X.envelope 0 (1/8) T ≤ (1+4*K)*(T/t)*X.envelope 0 (1/8) t := by
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have ht₀ := zero_lt_one.trans_le ht
  have hT := ht₀.trans_le htT
  have hB := (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/8)).trans (envelope_lower hs hu ht)
  have hB' := zero_lt_one.trans_le hB
  have hpow {x : ℝ} (hx : 1 ≤ x) : x^((1:ℝ)/8) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨r,hr,he⟩ := envelope_attained (θ := 1/8) hs hu (ht.trans htT)
  have hr₀ := zero_lt_one.trans_le hr.1
  rw [he]
  rcases le_total r t with hh|hh
  · rw [show T/r = (T/t)*(t/r) by field_simp, Real.mul_rpow (by positivity) (by positivity),
      mul_left_comm]
    refine mul_le_mul ?_ (le_envelope hs hu ⟨hr.1,hh⟩)
      (mul_nonneg (add_nonneg zero_le_one (X.fluct_nonneg _ _)) (by positivity)) (by positivity)
    exact (hpow ((one_le_div ht₀).mpr htT)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [hK]))
  have h₁ := flat_fluct_short h
    (((hs.1 0 (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r hr₀.le).2.1)
  have h₂ := ratio_short h hk hf ht hr₀.le
  have h₃ : 1 ≤ r/t := (one_le_div ht₀).mpr hh
  have h₄ : 1+X.fluct r 0 ≤ (1+4*K)*(r/t)*X.envelope 0 (1/8) t := by
    linarith only [h₁,h₂,one_le_mul_of_one_le_of_one_le h₃ hB,
      mul_le_mul_of_nonneg_left h₃ (mul_pos hK hB').le]
  refine (mul_le_mul h₄ (hpow ((one_le_div hr₀).mpr hr.2))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp

end Diagram

end TetrominoDeposition.Ages
