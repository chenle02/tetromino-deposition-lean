/-
Le Chen. Joining successive pieces and summing the costs of changing boxes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChainSeries
public import TetrominoDeposition.Ages.ChainLaw
public import TetrominoDeposition.Ages.ChainSplit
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

variable {u r l ξ B w : ℝ}

lemma chain_zero (hk : X.KernelInput) (hB : 0 < B) (z w V : ℝ) (F : Finset ℤ) :
    X.law.real (X.chainHigh 0 w V B z F) ≤ Real.exp (-z/2) := by
  rcases le_or_gt z 0 with hz | hz
  · exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by linarith only [hz]))
  have hnil : X.chainHigh 0 w V B z F =ᵐ[X.law] ∅ := by
    filter_upwards [hk.1] with ω hω
    refine iff_of_false ?_ (notMem_empty _)
    rintro ⟨y,_,hy⟩
    rw [score_instant hω.1 hω.2,zero_mul,sub_zero] at hy
    exact hy.not_ge (mul_pos hz hB).le
  rw [measureReal_def,measure_congr hnil,measure_empty,ENNReal.toReal_zero]
  exact (Real.exp_pos _).le

lemma chain_tail (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.BoxTail u r l ξ B)
    (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (hw : |w-u| ≤ l/4) (k : ℕ) :
    ∀ (z : ℝ) (F : Finset ℤ), (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) →
    X.law.real (X.chainHigh (k*r) w (X.speed u+(w-u)*ξ) B z F) ≤
      chainCost^k * Real.exp (-z/2) := by
  induction k with
  | zero =>
    intro z F _
    rw [Nat.cast_zero,zero_mul,pow_zero,one_mul]
    exact chain_zero hk hB z _ _ F
  | succ k ih =>
    intro z F hF
    let a := (k:ℝ)*r
    let V := X.speed u + (w-u)*ξ
    let S := fun (n : ℕ) (j : ℤ) =>
      X.chainHigh a w V B (z-n-2+|(j:ℝ)|/4) (shiftBox F (B/l) (ξ*r) j) ∩
        X.chainPiece a u r l ξ B F n
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hr
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    refine chain_series (S := S) (pow_nonneg chainCost_pos.le k) ?_ ?_
    · filter_upwards [hk.1] with ω hω
      exact chain_split hω.1 hω.2 ha hr hl hB hw hF
    intro n j
    unfold S
    rw [chain_indep h hk ha hr]
    exact mul_le_mul (ih _ _ (shiftBox_diameter _ _ _ _))
      (chainPiece_bound ht ha hr hF n) measureReal_nonneg
      (mul_nonneg (pow_nonneg chainCost_pos.le _) (Real.exp_pos _).le)

end Diagram

end TetrominoDeposition.Ages
