/-
Le Chen. Averages of squares of the profile are near the step variance. Book, Chapter 16
(E:tt-squares).
-/
module

public import TetrominoDeposition.Cell.SquaresTarget
public import TetrominoDeposition.Cell.SquaresAverage
public import TetrominoDeposition.Cell.SquaresLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical SquaresProof

universe u

namespace SquaresProof

/-- Translation gives the second moment of a block at any site. -/
lemma increment_second {μ : Law} (hp : ProfileInput μ) {l : ℕ}
    (hi : Integrable (fun X : Profile ℝ => X l ^ 2) μ) (x : ℤ) (j : ℕ) :
    Integrable (fun X => increment l x j X ^ 2) μ ∧
      ∫ X, increment l x j X ^ 2 ∂μ = (∫ X : Profile ℝ, X l ^ 2 ∂μ) / l := by
  have hf : Measurable (fun (X : Profile ℝ) (i : ℤ) =>
      X (x + (j:ℤ)*l + i) - X (x + (j:ℤ)*l)) := by fun_prop
  have hg : Measurable (fun X : Profile ℝ => X l ^ 2) := by fun_prop
  have ht := hp.2.2.1 (x + (j:ℤ)*l)
  have e : ∀ X : Profile ℝ, increment l x j X ^ 2 =
      (X (x + (j:ℤ)*l + l) - X (x + (j:ℤ)*l)) ^ 2 / l := fun X => by
    simp [increment, div_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
  simp only [e]
  constructor
  · rw [← ht] at hi
    exact ((integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mp hi).div_const _
  · conv_rhs => rw [← ht]
    rw [integral_map hf.aemeasurable hg.aestronglyMeasurable, ← integral_div]

end SquaresProof

/-- The averages of squares, from the list of blocks and the step variance. -/
theorem squares : SquaresSupply.{u} := by
  intro μ _ δ D hp hv hb β h0 h
  obtain ⟨-, Cv, hCv, hv⟩ := hv
  obtain ⟨C, m₀, hC, hm₀, hb⟩ := hb ⌈3/β⌉₊
  obtain ⟨A, n₀, hA, hlen⟩ := lengths (δ := δ) h0 h m₀
  refine ⟨9 * C + 24 * C + 6 * (Cv ^ 2 * A), n₀, by positivity, ?_⟩
  intro n hn l k m
  obtain ⟨hl, hm, hmm, hlm, hbias⟩ : 1 ≤ l ∧ 1 ≤ m ∧ m₀ ≤ m ∧ l ≤ m ^ ⌈3/β⌉₊ ∧
      ((l:ℝ) ^ (-δ)) ^ 2 ≤ A * (m:ℝ) ^ (-(1:ℝ)/28) := hlen n hn
  clear_value m k l
  refine ⟨hl, hm, fun x => ?_⟩
  obtain ⟨Ω, _, Q, _, Z, Y, hZ, mY, hU, hY, hi⟩ := hb m hmm l hl hlm x
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  have mI : Measurable (fun (X : Profile ℝ) (j : ℕ) => increment l x j X) := by
    unfold increment; fun_prop
  -- a statistic of the list has the same integral under both laws
  have key : ∀ φ : (ℕ → ℝ) → ℝ, Measurable φ →
      (Integrable (fun ω => φ fun j => Z j ω) Q ↔
        Integrable (fun X => φ fun j => increment l x j X) μ) ∧
      (∫ ω, φ (fun j => Z j ω) ∂Q) = ∫ X, φ (fun j => increment l x j X) ∂μ := by
    intro φ hφ
    have a1 := integrable_map_measure (μ := Q) (f := fun ω j => Z j ω)
      hφ.aestronglyMeasurable hZ.aemeasurable
    have a2 := integrable_map_measure (μ := μ) (f := fun X j => increment l x j X)
      hφ.aestronglyMeasurable mI.aemeasurable
    have b1 := integral_map (μ := Q) (φ := fun ω j => Z j ω) hZ.aemeasurable
      hφ.aestronglyMeasurable
    have b2 := integral_map (μ := μ) (φ := fun X j => increment l x j X) mI.aemeasurable
      hφ.aestronglyMeasurable
    rw [hZ.map_eq] at a1 b1
    exact ⟨a1.symm.trans a2, b1.symm.trans b2⟩
  have hsq : ∀ j, Integrable (fun ω => Z j ω ^ 2) Q ∧
      |(∫ ω, Z j ω ^ 2 ∂Q) - (D:ℝ)| ≤ Cv * (l:ℝ) ^ (-δ) := fun j => by
    obtain ⟨c1, c2⟩ := key (fun z => z j ^ 2) (by fun_prop)
    obtain ⟨d1, d2⟩ := increment_second hp (hv l hl).1 x j
    refine ⟨c1.mpr d1, ?_⟩
    have := (hv l hl).2
    rw [← d2, ← c2] at this
    exact this
  obtain ⟨r1, r2⟩ := average_bound hm hC.le (fun j => (hsq j).1) (fun j => (hsq j).2)
    mY hU hY hi
  obtain ⟨s1, s2⟩ := key
    (fun z => ((∑ j ∈ Finset.range m, z j ^ 2) / (m:ℝ) - D) ^ 2) (by fun_prop)
  refine ⟨s1.mp r1, s2.symm.trans_le (r2.trans ?_)⟩
  have t1 : 1 / Real.sqrt m ≤ (m:ℝ) ^ (-(1:ℝ)/28) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg m0.le]
    exact Real.rpow_le_rpow_of_exponent_le m1 (by norm_num)
  have t2 : 24 * C / Real.sqrt m ≤ 24 * C * (m:ℝ) ^ (-(1:ℝ)/28) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left t1 (by positivity)
  have t3 : (Cv * (l:ℝ) ^ (-δ)) ^ 2 ≤ Cv ^ 2 * (A * (m:ℝ) ^ (-(1:ℝ)/28)) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hbias (by positivity)
  linarith

end TetrominoDeposition.Gaussian
