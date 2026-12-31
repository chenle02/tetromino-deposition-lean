/-
Le Chen. B09 pure analytic and scale helpers: countable union real-measure bound, telescoping
reciprocal-square tsum bound, geometric series bounds, and ratio bounds for B from
PhysicalScaleProps and the stage-1 lower ratio.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusTarget
public import TetrominoDeposition.Cell.PhysicalScaleRatioClosure
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.OuterMeasure.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

namespace PhysicalModulus

lemma measureReal_iUnion_le_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Countable ι] {B : ι → Set Ω} {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hs : Summable c) (hB : ∀ i, P.real (B i) ≤ c i) :
    P.real (⋃ i, B i) ≤ ∑' i, c i := by
  have h1 : P (⋃ i, B i) ≤ ∑' i, P (B i) := measure_iUnion_le B
  have h2 : ∀ i, P (B i) ≤ ENNReal.ofReal (c i) := by
    intro i
    have hne : P (B i) ≠ ∞ := measure_ne_top P (B i)
    have hto : (P (B i)).toReal ≤ c i := by
      simpa only [measureReal_def] using hB i
    exact (ENNReal.le_ofReal_iff_toReal_le hne (hc i)).mpr hto
  have h3 : (∑' i, P (B i)) ≤ ∑' i, ENNReal.ofReal (c i) := tsum_le_tsum h2
  have h4 : (∑' i, ENNReal.ofReal (c i)) = ENNReal.ofReal (∑' i, c i) :=
    (ENNReal.ofReal_tsum_of_nonneg hc hs).symm
  have h5 : P (⋃ i, B i) ≤ ENNReal.ofReal (∑' i, c i) :=
    le_trans (le_trans h1 h3) (le_of_eq h4)
  have htop : P (⋃ i, B i) ≠ ∞ := measure_ne_top P _
  have hnn : 0 ≤ ∑' i, c i := tsum_nonneg hc
  exact (ENNReal.le_ofReal_iff_toReal_le htop hnn).mp h5

lemma sum_range_telescope (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (g i - g (i + 1)) = g 0 - g N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

def modLinRec (c r : ℝ) (n : ℕ) : ℝ := (c + (n : ℝ) * r)⁻¹

lemma modLinRec_step {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (n : ℕ) :
    ((c + ((n : ℝ) + 1) * r)⁻¹) ^ 2 ≤
      r⁻¹ * (modLinRec c r n - modLinRec c r (n + 1)) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hxn : (0 : ℝ) ≤ (n : ℝ) * r := mul_nonneg hn0 hr.le
  have hxn1 : (0 : ℝ) ≤ ((n : ℝ) + 1) * r := mul_nonneg (by linarith) hr.le
  have hA : 0 < c + (n : ℝ) * r := add_pos_of_pos_of_nonneg hc hxn
  have hB : 0 < c + ((n : ℝ) + 1) * r := add_pos_of_pos_of_nonneg hc hxn1
  have hAB : c + (n : ℝ) * r ≤ c + ((n : ℝ) + 1) * r := by
    have h1 : (n : ℝ) * r ≤ ((n : ℝ) + 1) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    linarith
  unfold modLinRec
  push_cast
  rw [inv_sub_inv (ne_of_gt hA) (ne_of_gt hB)]
  have hnum : c + ((n : ℝ) + 1) * r - (c + (n : ℝ) * r) = r := by ring
  rw [hnum]
  have hrmul : r⁻¹ * (r / ((c + (n : ℝ) * r) * (c + ((n : ℝ) + 1) * r))) =
      ((c + (n : ℝ) * r) * (c + ((n : ℝ) + 1) * r))⁻¹ := by
    field_simp [ne_of_gt hr, ne_of_gt hA, ne_of_gt hB]
  rw [hrmul]
  rw [inv_pow, pow_two]
  exact inv_anti₀ (mul_pos hA hB) (mul_le_mul_of_nonneg_right hAB hB.le)

lemma recipSq_shift_summable (c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    Summable (fun n : ℕ => ((c + ((n : ℝ) + 1) * r)⁻¹) ^ 2) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr hbase
    simpa using h
  have hq2 : Summable (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) := by
    simpa only [← inv_pow] using hshift
  apply Summable.of_nonneg_of_le
    (f := fun n : ℕ => (r⁻¹) ^ 2 * (((n : ℝ) + 1)⁻¹) ^ 2)
    (g := fun n : ℕ => ((c + ((n : ℝ) + 1) * r)⁻¹) ^ 2)
  · intro n
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact pow_nonneg (inv_nonneg.mpr (add_pos_of_pos_of_nonneg hc
      (mul_nonneg (by linarith) hr.le)).le) 2
  · intro n
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : 0 < c + ((n : ℝ) + 1) * r :=
      add_pos_of_pos_of_nonneg hc (mul_nonneg (by linarith) hr.le)
    have hx : 0 < ((n : ℝ) + 1) * r := mul_pos (by linarith) hr
    have hle : ((n : ℝ) + 1) * r ≤ c + ((n : ℝ) + 1) * r := le_add_of_nonneg_left hc.le
    have hinv : (c + ((n : ℝ) + 1) * r)⁻¹ ≤ (((n : ℝ) + 1) * r)⁻¹ := inv_anti₀ hx hle
    have hp := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 2
    have hid : (((n : ℝ) + 1) * r)⁻¹ ^ 2 =
        (r⁻¹) ^ 2 * (((n : ℝ) + 1)⁻¹) ^ 2 := by
      rw [mul_inv, mul_pow]
      ring
    exact le_of_le_of_eq hp hid
  · exact hq2.mul_left ((r⁻¹) ^ 2)

lemma recipSq_shift_tsum_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (∑' n : ℕ, ((c + ((n : ℝ) + 1) * r)⁻¹) ^ 2) ≤ r⁻¹ * c⁻¹ := by
  have hs_f := recipSq_shift_summable c r hc hr
  have hf_nonneg : ∀ n : ℕ, 0 ≤ ((c + ((n : ℝ) + 1) * r)⁻¹) ^ 2 := by
    intro n
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact pow_nonneg (inv_nonneg.mpr (add_pos_of_pos_of_nonneg hc
      (mul_nonneg (by linarith) hr.le)).le) 2
  have hpartial : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, ((c + ((i : ℝ) + 1) * r)⁻¹) ^ 2) ≤ r⁻¹ * c⁻¹ := by
    intro N
    have hsum_le : (∑ i ∈ Finset.range N, ((c + ((i : ℝ) + 1) * r)⁻¹) ^ 2) ≤
        ∑ i ∈ Finset.range N, r⁻¹ * (modLinRec c r i - modLinRec c r (i + 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact modLinRec_step hc hr i
    rw [← Finset.mul_sum, sum_range_telescope] at hsum_le
    have h0 : modLinRec c r 0 = c⁻¹ := by simp [modLinRec]
    have hNpos : 0 ≤ modLinRec c r N := by
      unfold modLinRec
      exact inv_nonneg.mpr (add_pos_of_pos_of_nonneg hc
        (mul_nonneg (Nat.cast_nonneg N) hr.le)).le
    have hsub : modLinRec c r 0 - modLinRec c r N ≤ modLinRec c r 0 := sub_le_self _ hNpos
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hr.le)
    rw [h0] at hmul hsum_le
    exact le_trans hsum_le hmul
  have hlim : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((c + ((i : ℝ) + 1) * r)⁻¹) ^ 2)
      atTop (𝓝 (∑' n : ℕ, ((c + ((n : ℝ) + 1) * r)⁻¹) ^ 2)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hf_nonneg _).mp hs_f.hasSum
  exact le_of_tendsto hlim (by filter_upwards [] with x; exact hpartial x)

lemma geom_partial_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), q ^ j) ≤ (1 - q)⁻¹ := by
  have hs : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq0.le hq1
  have hle := hs.sum_le_tsum (Finset.range (J + 1)) (fun j _ => pow_nonneg hq0.le j)
  rw [tsum_geometric_of_lt_one hq0.le hq1] at hle
  exact hle

lemma lin_geom_partial_le {q : ℝ} (hq0 : 0 < q) (hq1 : ‖q‖ < 1) (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), (j : ℝ) * q ^ j) ≤ ∑' j : ℕ, (j : ℝ) * q ^ j := by
  have hs : Summable (fun j : ℕ => (j : ℝ) * q ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq1
  exact hs.sum_le_tsum _ (fun j _ => mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hq0.le j))

lemma b_sq_ratio_le {B : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    {L D : ℝ} (hL : 0 < L) (hLD : L ≤ D) :
    (B D) ^ 2 / (B L) ^ 2 ≤ D / L := by
  have hD0 : 0 < D := lt_of_lt_of_le hL hLD
  have hBs : 0 < B L := hpos L hL
  have hBt : 0 < B D := hpos D hD0
  have hsr := hsqrt L D hL hLD
  have hsq := pow_le_pow_left₀ (div_nonneg hBt.le hBs.le) hsr 2
  rw [div_pow, Real.sq_sqrt (div_nonneg hD0.le hL.le)] at hsq
  exact hsq

lemma b_ratio_lower_le {B : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    {c₀ a₀ a s t : ℝ} (hc₀ : 0 < c₀) (_ha : 0 < a) (haa : a ≤ a₀)
    (hs : 0 < s) (hst : s ≤ t) (hst1 : s / t ≤ 1)
    (hLow : c₀ * (t / s) ^ a₀ ≤ B t / B s) :
    B s / B t ≤ (1 / c₀) * (s / t) ^ a := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hBs : 0 < B s := hpos s hs
  have hBt : 0 < B t := hpos t ht
  have hRpos : 0 < (t / s) ^ a₀ := Real.rpow_pos_of_pos (div_pos ht hs) a₀
  have hKpos : 0 < c₀ * (t / s) ^ a₀ := mul_pos hc₀ hRpos
  have h1 : (c₀ * (t / s) ^ a₀) * B s ≤ B t := (le_div_iff₀ hBs).mp hLow
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hKpos.le)
  have hK_ne : (c₀ * (t / s) ^ a₀) ≠ 0 := ne_of_gt hKpos
  have hleft : (c₀ * (t / s) ^ a₀)⁻¹ * ((c₀ * (t / s) ^ a₀) * B s) = B s := by
    rw [← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul]
  rw [hleft] at h2
  have hinvr : (s / t) ^ a₀ = ((t / s) ^ a₀)⁻¹ := by
    rw [← inv_div t s, Real.inv_rpow (le_of_lt (div_pos ht hs))]
  have hdiv1 : B s / B t ≤ (1 / c₀) * (s / t) ^ a₀ := by
    apply (div_le_iff₀ hBt).mpr
    rw [hinvr]
    have hKexpr : (c₀ * (t / s) ^ a₀)⁻¹ = (1 / c₀) * ((t / s) ^ a₀)⁻¹ := by
      rw [mul_inv, one_div]
    rw [← hKexpr]
    exact h2
  have hx0 : 0 < s / t := div_pos hs ht
  have hRle : (s / t) ^ a₀ ≤ (s / t) ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hst1 haa
  have hmul : (1 / c₀) * (s / t) ^ a₀ ≤ (1 / c₀) * (s / t) ^ a :=
    mul_le_mul_of_nonneg_left hRle (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hc₀.le)
  exact le_trans hdiv1 hmul

end PhysicalModulus

end TetrominoDeposition.Cell
