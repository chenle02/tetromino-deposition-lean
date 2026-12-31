/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.NestedReal
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Exchange.OptionsNested
public import TetrominoDeposition.Shells.Variables.Counting
public import TetrominoDeposition.Sh.UprightRefillProofCondition

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

open Shells.Variables (indices)

/-- Real n version of Exchange.nestedPower (OptionsNested). Use the existing count and the real
index size lemma without rounding n. -/
theorem nested_real.{w} (ε : ℝ) (hε : 0 < ε) : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧
    ∀ (c : ℝ) (d : ℕ) (e e' : ℝ), 0 ≤ c → 0 < d → 0 < e → e < e' →
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ n : ℝ, 1 ≤ n →
    ∀ (Ω : Type u) (A : Type w) [MeasurableSpace Ω] (μ : Measure Ω)
      (centres : ℕ → Finset A) (first : ℕ → A → Ω → ℝ≥0∞)
      (child : ℕ → A → ℕ → A → Ω → ℝ≥0∞) (Out : ℕ → A → (Ω → ℝ≥0∞) → Prop),
      Nested μ (indices e e' n) d c q centres first child Out →
      μ {ω | ∃ B ⊆ indices e e' n, ε * ((indices e e' n).card : ℝ) < (B.card : ℝ) ∧
        Seen d centres first child B ω} ≤ ENNReal.ofReal (K * n ^ (-κ)) := by
  refine ⟨(1/4) ^ ε⁻¹,by positivity,
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity),?_⟩
  set q : ℝ := (1/4) ^ ε⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hqε : 2 * q ^ ε = (2:ℝ)⁻¹ := by
    rw [hq,← Real.rpow_mul (by norm_num),inv_mul_cancel₀ hε.ne',Real.rpow_one]; norm_num
  intro c d e e' hc hd he hee
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨4*d*c*q⁻¹+1,(e'-e)/d,by positivity,div_pos (sub_pos.mpr hee) hd',?_⟩
  intro n hn Ω A _ μ centres first child Out h
  refine (nestedCount Ω A μ _ _ d c q ε centres first child Out hd hc hq0 hq1 hε h).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : (2:ℝ) ^ (-((e'-e) * (Real.log n / Real.log 2) / d)) = n ^ (-((e'-e)/d)) := by
    rw [Real.rpow_def_of_pos two_pos,Real.rpow_def_of_pos hn0]
    congr 1
    field_simp
  have key : (2 * q ^ ε) ^ (((indices e e' n).card : ℝ) / d) ≤
      2 * n ^ (-((e'-e)/d)) := by
    rw [hqε,Real.inv_rpow two_pos.le,← Real.rpow_neg two_pos.le,← hp]
    calc (2:ℝ) ^ (-(((indices e e' n).card : ℝ) / d)) ≤
          2 ^ (1 + -((e'-e) * (Real.log n / Real.log 2) / d)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have h3 := div_le_div_of_nonneg_right (Variables.indices_size he hee hn) hd'.le
          rw [sub_div,div_mul_eq_mul_div, mul_div_assoc] at h3
          have h4 : 1 / (d:ℝ) ≤ 1 := (div_le_one hd').mpr hd1
          linarith
      _ = _ := by rw [Real.rpow_add two_pos,Real.rpow_one]
  have h0 : 0 ≤ n ^ (-((e'-e)/d)) := by positivity
  calc _ ≤ 2 * d * c * q⁻¹ * (2 * n ^ (-((e'-e)/d))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ ≤ _ := by linarith [show 2 * d * c * q⁻¹ * (2 * n ^ (-((e'-e)/d))) =
        4*d*c*q⁻¹ * n ^ (-((e'-e)/d)) by ring]

end TetrominoDeposition.Sh.Upright.Refill
