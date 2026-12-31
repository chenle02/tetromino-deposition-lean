/-
Le Chen. A sufficient allowance for finitely many sites and a dyadic choice. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.HorizonRatio
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {w r T Q D U K : ℝ}

def largeBudget (T Q U : ℝ) : ℝ := max T (max (2*U) (4*((4*Q+3)*U^2)))

lemma rise_allowance (hT : 1 ≤ T) (hr : r ≤ T) (hQ : 0 ≤ Q)
    (hw : 0 ≤ w) (hs : w ≤ Q*(r+D)) (hd : largeBudget T Q U ≤ D) :
    U + Real.sqrt ((2*(⌈w⌉₊:ℝ)+1)*U^2) ≤ D := by
  obtain ⟨hTD,hU,hD⟩ := show T ≤ D ∧ 2*U ≤ D ∧ 4*((4*Q+3)*U^2) ≤ D from by
    simpa only [largeBudget,max_le_iff] using hd
  have hp := zero_lt_one.trans_le (hT.trans hTD)
  have hx : 2*(⌈w⌉₊:ℝ)+1 ≤ (4*Q+3)*D := by
    have he := Nat.ceil_lt_add_one hw
    linarith only [he,hs,mul_le_mul_of_nonneg_left (hr.trans hTD) hQ,hT,hTD]
  have hy : Real.sqrt ((2*(⌈w⌉₊:ℝ)+1)*U^2) ≤ D/2 := by
    refine Real.sqrt_le_iff.mpr ⟨half_pos hp |>.le,?_⟩
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg U),
      mul_le_mul_of_nonneg_right hD hp.le]
  linarith only [hU,hy]

lemma least_dyadic {P : ℝ → Prop} (h : ∀ᶠ K in atTop, P K) :
    ∃ n : ℕ, IsLeast {m : ℕ | P (2^m)} n := by
  classical
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually h).exists
  have he : ∃ n : ℕ, P (2^n) := ⟨n,hn⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hi => Nat.find_min' he hi⟩

end Diagram

end TetrominoDeposition.Ages
