/-
Le Chen. Total variation charge on failure of a suffix test. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FailureVariationPin
public import TetrominoDeposition.Ages.FailureSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma failure_charge_sum {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {u T z B : ℝ} {N : ℕ} {E : Set Ω} (h : LineInput.{v})
    (hb : ∀ i : ℕ, i ≤ N → (∫ ω in E, |X.changedScore u T z i ω| ∂X.law) ≤ B) :
    (∫ ω in E, X.badCharge u T z N ω ∂X.law) ≤ 2 * ((N:ℝ)+1) * B := by
  let F (i : ℕ) (ω : Ω) := |X.changedScore u T z i ω|
  have hi (i : ℕ) (_ : i ∈ Finset.range (N+1)) : Integrable (F i) (X.law.restrict E) :=
    (X.changed_score h u T z i).1.abs.integrableOn
  have hs := (integrable_finsetSum _ hi).const_mul 2
  refine (integral_mono (X.badCharge_integrable h u T z N).integrableOn hs
    (X.badCharge_le u T z N)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ hi,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (Finset.sum_le_sum (s := Finset.range (N+1))
    (fun i hi => hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma failure_changed {c C H : ℝ} (hc : 0 < c) (hC : 0 < C) (hH : 0 < H) (a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u T z : ℝ},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → X.GradientInput a H →
      |u| ≤ a → 1 ≤ T → 0 ≤ z → ∀ (N : ℕ) (E : Set Ω), X.Reads (X.future z) E →
      (∫ ω in E, X.badCharge u T z N ω ∂X.law) ≤
        L*(1+T+N)^4*Real.sqrt (X.law.real E) := by
  obtain ⟨K,hK,hs⟩ := failure_sites.{v} hc hC a
  refine ⟨2*H*K,by positivity,?_⟩
  intro Ω _ X u T z h hk hsc hg hu hT hz N E he
  have hT₀ := zero_le_one.trans hT
  let B := H * (K*(1+T+N)^3*Real.sqrt (X.law.real E))
  have hb (i : ℕ) (hi : i ≤ N) :
      (∫ ω in E, |X.changedScore u T z i ω| ∂X.law) ≤ B := by
    obtain ⟨hsum,hb⟩ := hs (u := u) h hk hsc hT hz E i
    refine (failure_pin h hk hg hu hT₀ hz he i hsum).trans (mul_le_mul_of_nonneg_left
      (hb.trans ?_) hH.le)
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg i)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ 3) hK.le) (Real.sqrt_nonneg _)
    exact add_le_add_right (Nat.cast_le.mpr hi) _
  refine (failure_charge_sum h hb).trans ?_
  have hN : (N:ℝ)+1 ≤ 1+T+N := by linarith only [hT₀]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN zero_le_two)
    (show 0 ≤ B by unfold B; positivity)).trans_eq ?_
  unfold B
  ring

end TetrominoDeposition.Ages.Diagram
