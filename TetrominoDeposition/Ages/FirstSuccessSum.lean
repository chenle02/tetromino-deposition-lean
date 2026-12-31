/-
Le Chen. Summing the successive first-success events up to a finite index. Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma first_success_sum {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {Y : Ω → ℝ} {B R : ℝ} {E : ℕ → Set Ω},
      1 ≤ B → Integrable Y P → Monotone E → (∀ j, NullMeasurableSet (E j) P) →
      (∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ R → P.real (E j)ᶜ ≤ 4*Real.exp (-c*j)) →
      (∫ ω in E 1, Y ω ∂P) ≤ H*B*P.real (E 1) →
      (∀ j : ℕ, 1 ≤ j → (∫ ω in E (j+1) \ E j, Y ω ∂P) ≤
        H*((j:ℝ)+1)*B*P.real (E (j+1) \ E j)) →
      ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ R → (∫ ω in E n, Y ω ∂P) ≤ K*B := by
  let f := fun j : ℕ => ((j:ℝ)+1)*Real.exp (-c*j)
  have hf : Summable f := by
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 1 hc).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hc)).congr fun j => ?_
    simp only [f,pow_one,pow_zero,add_mul]
  have hp (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  refine ⟨H+4*H*(∑' j, f j),add_pos_of_pos_of_nonneg hH
    (mul_nonneg (by positivity) (tsum_nonneg hp)),?_⟩
  intro Ω _ P _ Y B R E hB hi hm he ht h₁ hstep n hn hn'
  have hB' := zero_lt_one.trans_le hB
  refine le_trans (b := (H+4*H*∑ j ∈ Finset.range n, f j)*B) ?_
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun j _ => hp j) (by positivity))) hB'.le)
  induction n, hn using Nat.le_induction with
  | base =>
    refine h₁.trans ((mul_le_of_le_one_right (by positivity) measureReal_le_one).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ => hp j))) hB'.le
  | succ n hn ih =>
    have hnR := (Nat.cast_le.mpr (Nat.le_succ n)).trans hn'
    have hsub : E (n+1) \ E n ⊆ (E n)ᶜ := fun _ h => h.2
    have hmass : P.real (E (n+1) \ E n) ≤ 4*Real.exp (-c*n) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (ht n hn hnR)
    have hdiff := (hstep n hn).trans (mul_le_mul_of_nonneg_left hmass (by positivity))
    rw [setIntegral_sdiff₀ (he n) hi.integrableOn (hm (Nat.le_succ n))] at hdiff
    rw [Finset.sum_range_succ]
    have hf' : f n = ((n:ℝ)+1)*Real.exp (-c*n) := rfl
    rw [hf']
    linarith only [hdiff,ih hnR]

end TetrominoDeposition.Ages.Diagram
