/-
Le Chen. T5 of the short route: at bounded durations the point tails give one bound for all
pairs in a bounded window, by a union over boundedly many pairs.
-/
module

public import TetrominoDeposition.Goe.GeoEstimateTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe
namespace Geo

/-- Inside the strip the centred passage is at most a constant times u, at bounded durations. -/
lemma InStrip.abs_bound {c C u : ℝ} {w : Weights} {i l j : ℤ} {L K : ℕ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hK : L ≤ K) (hd : |(j : ℝ) - i| ≤ 2 * K)
    (h : InStrip c C u w i l L j) : |centred w i l L j| ≤ C * (9 * K ^ 2 + 1) * K * u := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hK' : (L : ℝ) ≤ K := by exact_mod_cast hK
  set s := (L : ℝ) ^ (1 / 3 : ℝ)
  have s1 : 1 ≤ s := Real.one_le_rpow hL' (by norm_num)
  have sK : s ≤ K := (Real.rpow_le_self_of_one_le hL' (by norm_num)).trans hK'
  have hS : 1 ≤ (L : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hL' (by norm_num)
  have ho : |offset i L j| ≤ 3 * K := by
    unfold offset
    rw [abs_div, abs_of_pos (by linarith : 0 < (L : ℝ) ^ (2 / 3 : ℝ))]
    refine (div_le_self (abs_nonneg _) hS).trans ?_
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  have ho2 : offset i L j ^ 2 ≤ 9 * K ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) ho 2
    rw [sq_abs] at this
    linarith [this]
  have key : (C * offset i L j ^ 2 + C * u) * s ≤ C * (9 * K ^ 2 + 1) * K * u := by
    have h1 : C * offset i L j ^ 2 + C * u ≤ C * (9 * K ^ 2 + 1) * u := by
      have : offset i L j ^ 2 ≤ 9 * K ^ 2 * u :=
        ho2.trans (le_mul_of_one_le_right (by positivity) hu)
      nlinarith [mul_le_mul_of_nonneg_left this hC]
    calc _ ≤ C * (9 * K ^ 2 + 1) * u * K :=
          mul_le_mul h1 sK (by linarith) (by positivity)
      _ = _ := by ring
  have up : (-(c * offset i L j ^ 2) + C * u) * s ≤ (C * offset i L j ^ 2 + C * u) * s := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have : 0 ≤ c * offset i L j ^ 2 := by positivity
    have : 0 ≤ C * offset i L j ^ 2 := by positivity
    linarith
  rw [abs_le]
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- **Bounded durations.** For L at most K, off a set of probability C exp(-u), the centred passage
is at most C u in absolute value at all reachable pairs within K of the label a. -/
theorem bounded_tail (hp : PointTail) (K : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ (l a : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → L ≤ K → 1 ≤ u →
        μ {τ | ∃ i j : ℤ, Reach i L j ∧ |(i : ℝ) - a| ≤ K ∧ |(j : ℝ) - a| ≤ K ∧
          C * u < |centred (w τ) i l L j|} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  obtain ⟨c, C, hc, hC, h⟩ := hp
  refine ⟨C * (9 * K ^ 2 + 1) * K + (2 * K + 1) ^ 2 * C, by positivity, ?_⟩
  intro T _ μ _ w hw l a L u hL hK hu
  let S : Finset (ℤ × ℤ) := Finset.Icc (a - K) (a + K) ×ˢ Finset.Icc (a - K) (a + K)
  have hS : S.card = (2 * K + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, ← sq]
    congr 1
    omega
  have mem {i : ℤ} (hi : |(i : ℝ) - a| ≤ K) : i ∈ Finset.Icc (a - K) (a + K) := by
    have : |i - a| ≤ (K : ℤ) := by exact_mod_cast hi
    rw [abs_le] at this
    rw [Finset.mem_Icc]
    omega
  have sub : {τ | ∃ i j : ℤ, Reach i L j ∧ |(i : ℝ) - a| ≤ K ∧ |(j : ℝ) - a| ≤ K ∧
      (C * (9 * K ^ 2 + 1) * K + (2 * K + 1) ^ 2 * C) * u < |centred (w τ) i l L j|} ⊆
      ⋃ p ∈ S, {τ | Reach p.1 L p.2 ∧ ¬ InStrip c C u (w τ) p.1 l L p.2} := by
    rintro τ ⟨i, j, r, hi, hj, hlt⟩
    refine mem_iUnion₂.2 ⟨(i, j), Finset.mk_mem_product (mem hi) (mem hj), r, fun hs => ?_⟩
    have hd : |(j : ℝ) - i| ≤ 2 * K := by
      rw [abs_le] at hi hj ⊢
      constructor <;> linarith
    have := hs.abs_bound hc.le hC.le hu hL hK hd
    have : 0 ≤ (2 * (K : ℝ) + 1) ^ 2 * C * u := by positivity
    linarith
  have one (p : ℤ × ℤ) : μ {τ | Reach p.1 L p.2 ∧ ¬ InStrip c C u (w τ) p.1 l L p.2} ≤
      ENNReal.ofReal (C * Real.exp (-u)) := by
    by_cases r : Reach p.1 L p.2
    · refine le_trans (measure_mono ?_) (h T μ w hw p.1 l p.2 L u hL r hu)
      exact fun τ hτ => And.right hτ
    · simp [r]
  calc _ ≤ ∑ p ∈ S, μ {τ | Reach p.1 L p.2 ∧ ¬ InStrip c C u (w τ) p.1 l L p.2} :=
        (measure_mono sub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal (C * Real.exp (-u)) := Finset.sum_le_sum fun p _ => one p
    _ = ENNReal.ofReal ((2 * K + 1) ^ 2 * (C * Real.exp (-u))) := by
        rw [Finset.sum_const, hS, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        push_cast
        rfl
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ C * (9 * (K : ℝ) ^ 2 + 1) * K * Real.exp (-u) := by positivity
        linarith

end Geo
end TetrominoDeposition.Goe
