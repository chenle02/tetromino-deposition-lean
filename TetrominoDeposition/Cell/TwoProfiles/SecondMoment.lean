/-
Le Chen. A polynomial second moment for the difference of the two profiles. Book, Chapter 15.
The power of t is not optimal; the failure probability of the search beats every power.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Range
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

lemma summable_depth (a : ℝ) :
    Summable (fun d : ℕ => (1 / 2 : ℝ) ^ d * (a * ((d:ℝ) + 2) ^ 4)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 4
    (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  have h2 := ((summable_nat_add_iff 2).mpr h).mul_left (4 * a)
  refine h2.congr fun d => ?_
  push_cast
  rw [pow_add]
  ring

variable {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ]

/-- The part of the difference beyond the initial value at the site. -/
lemma range_moment {K : ℕ → ℝ} (hK : SpatialMoments σ id K) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}, MarkedClocks α P N M →
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ k : ℤ,
        ∫⁻ p, ENNReal.ofReal ((height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0 -
          p.2 k) ^ 2) ∂(P.prod σ) ≤ ENNReal.ofReal (A * (t:ℝ) ^ 5) := by
  set a : ℝ := 1024 * (1 + |K 4|) with ha
  have ha0 : 0 < a := by positivity
  let w : ℕ → ℝ := fun d => a * ((d:ℝ) + 2) ^ 4
  have hw : ∀ d, 0 ≤ w d := fun d => by positivity
  have hs : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ d * w d) := summable_depth a
  set T := ∑' d : ℕ, (1 / 2 : ℝ) ^ d * w d with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun d => mul_nonneg (by positivity) (hw d)
  refine ⟨a * 195 ^ 5 + T, by positivity, ?_⟩
  intro Ω _ P _ N M α hm t ht k
  obtain ⟨hdepth, hgood⟩ := depth_and_good (P := P) (N := N) hm.1
  let E : ℕ → Set Ω := fun d => {ω | chain (N ω) 0 d k (Ioc 0 t)}
  let E' : ℕ → Set Ω := fun d => toMeasurable P (E d)
  set n := ⌈192 * (t:ℝ)⌉₊ with hn
  have hn1 : 192 * (t:ℝ) ≤ n := Nat.le_ceil _
  have hn2 : (n:ℝ) ≤ 193 * t := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 192 * (t:ℝ) by positivity)
    linarith
  have hn0 : 1 ≤ n := by
    have : (1:ℝ) ≤ n := by linarith
    exact_mod_cast this
  let g : ℕ → ℝ := fun d => (if d < n then w d else 0) + (1 / 2 : ℝ) ^ d * w d
  have hg0 : ∀ d, 0 ≤ g d := fun d =>
    add_nonneg (by split_ifs <;> [exact hw d; exact le_rfl]) (mul_nonneg (by positivity) (hw d))
  let g₁ : ℕ → ℝ := fun d => if d < n then w d else 0
  have hf1 : HasSum g₁ (∑ d ∈ Finset.range n, w d) := by
    have h : HasSum g₁ (∑ d ∈ Finset.range n, g₁ d) :=
      hasSum_sum_of_ne_finset_zero fun d hd => by
        have : ¬ d < n := fun h => hd (Finset.mem_range.mpr h)
        simp only [g₁, this, ite_false]
    have e : ∑ d ∈ Finset.range n, g₁ d = ∑ d ∈ Finset.range n, w d :=
      Finset.sum_congr rfl fun d hd => by
        simp only [g₁, Finset.mem_range.mp hd, ite_true]
    rwa [e] at h
  have hgs : HasSum g (∑ d ∈ Finset.range n, w d + T) := hf1.add hs.hasSum
  -- pointwise: split by the depth of the search
  have hpt : ∀ᵐ p ∂(P.prod σ), ENNReal.ofReal
      ((height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0 - p.2 k) ^ 2) ≤
      ∑' d, (E' d).indicator (fun _ => (1:ℝ≥0∞)) p.1 *
        ENNReal.ofReal (osc p.2 k (d+1) ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood] with p hp
    classical
    have hex := hp.2 0 t (zero_le (a := t)) k
    set d := Nat.find hex with hd
    have hd1 : ¬chain (N p.1) 0 (d+1) k (Ioc 0 t) := Nat.find_spec hex
    have hd0 : p.1 ∈ E d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · show chain (N p.1) 0 d k (Ioc 0 t)
        rw [h]; trivial
      · have := Nat.find_min hex (m := d - 1) (by omega)
        rw [not_not, show d - 1 + 1 = d by omega] at this
        exact this
    have h1 := difference_range hp (marks (M p.1)) hd1 p.2
    have h2 : (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0 - p.2 k) ^ 2 ≤
        osc p.2 k (d+1) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_trans ?_ (le_tsum _ d))
    rw [indicator_of_mem (subset_toMeasurable P (E d) hd0), one_mul]
  have hterm : ∀ d, ∫⁻ p, (E' d).indicator (fun _ => (1:ℝ≥0∞)) p.1 *
      ENNReal.ofReal (osc p.2 k (d+1) ^ 2) ∂(P.prod σ) ≤ ENNReal.ofReal (g d) := by
    intro d
    have hEm : MeasurableSet (E' d) := measurableSet_toMeasurable P (E d)
    have hom : Measurable (fun X : Profile ℝ => ENNReal.ofReal (osc X k (d+1) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((osc_meas k (d+1)).pow_const 2)
    rw [lintegral_prod_mul (measurable_const.indicator hEm).aemeasurable hom.aemeasurable,
      lintegral_indicator hEm, setLIntegral_const, one_mul, measure_toMeasurable]
    have ho : ∫⁻ X, ENNReal.ofReal (osc X k (d+1) ^ 2) ∂σ ≤ ENNReal.ofReal (w d) := by
      refine (osc_sq hK k (d+1)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp only [w, ha]; push_cast; ring
    by_cases hdn : d < n
    · calc P (E d) * ∫⁻ X, ENNReal.ofReal (osc X k (d+1) ^ 2) ∂σ
          ≤ 1 * ENNReal.ofReal (w d) := mul_le_mul' prob_le_one ho
        _ ≤ ENNReal.ofReal (g d) := by
            rw [one_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [g, hdn, ite_true]
            exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hw d))
    · have hdn' : n ≤ d := not_lt.mp hdn
      have hr := chain_tail hdepth t k (d := d)
        (hn1.trans (by exact_mod_cast hdn')) (hn0.trans hdn')
      have hP : P (E d) ≤ ENNReal.ofReal ((1 / 2) ^ d) := by
        rw [← ofReal_measureReal (measure_ne_top P (E d))]
        exact ENNReal.ofReal_le_ofReal hr
      calc P (E d) * ∫⁻ X, ENNReal.ofReal (osc X k (d+1) ^ 2) ∂σ
          ≤ ENNReal.ofReal ((1 / 2) ^ d) * ENNReal.ofReal (w d) := mul_le_mul' hP ho
        _ = ENNReal.ofReal (g d) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            simp only [g, hdn, ite_false, zero_add]
  have hmeas : ∀ d, AEMeasurable (fun p : Ω × Profile ℝ =>
      (E' d).indicator (fun _ => (1:ℝ≥0∞)) p.1 * ENNReal.ofReal (osc p.2 k (d+1) ^ 2))
      (P.prod σ) := fun d =>
    (((measurable_const.indicator (measurableSet_toMeasurable P (E d))).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp
        (((osc_meas k (d+1)).pow_const 2).comp measurable_snd))).aemeasurable
  have hsum : ∑ d ∈ Finset.range n, w d ≤ a * 195 ^ 5 * (t:ℝ) ^ 5 := by
    have h1 : ∀ d ∈ Finset.range n, w d ≤ a * (195 * (t:ℝ)) ^ 4 := fun d hd => by
      have h2 : (d:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hd).le
      simp only [w]
      gcongr
      linarith
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    calc ∑ d ∈ Finset.range n, w d ≤ n * (a * (195 * (t:ℝ)) ^ 4) := h3
      _ ≤ (195 * t) * (a * (195 * (t:ℝ)) ^ 4) := by gcongr; linarith
      _ = _ := by ring
  have ht5 : (1:ℝ) ≤ (t:ℝ) ^ 5 := one_le_pow₀ ht
  calc _ ≤ ∫⁻ p, ∑' d, (E' d).indicator (fun _ => (1:ℝ≥0∞)) p.1 *
        ENNReal.ofReal (osc p.2 k (d+1) ^ 2) ∂(P.prod σ) := lintegral_mono_ae hpt
    _ = ∑' d, ∫⁻ p, (E' d).indicator (fun _ => (1:ℝ≥0∞)) p.1 *
        ENNReal.ofReal (osc p.2 k (d+1) ^ 2) ∂(P.prod σ) := lintegral_tsum hmeas
    _ ≤ ∑' d, ENNReal.ofReal (g d) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' d, g d) := (ENNReal.ofReal_tsum_of_nonneg hg0 hgs.summable).symm
    _ ≤ _ := by
        rw [hgs.tsum_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left ht5 hT0]

/-- E U² is polynomial in the age and the site, on every clock space. -/
theorem second_moment {K : ℕ → ℝ} (hK : SpatialMoments σ id K) (h0 : ∀ᵐ X ∂σ, X 0 = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}, MarkedClocks α P N M →
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ k : ℤ,
        Integrable (fun p : Ω × Profile ℝ =>
          (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0) ^ 2) (P.prod σ) ∧
        (∫ p, (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0) ^ 2
          ∂(P.prod σ)) ≤ A * ((t:ℝ) ^ 5 + (k:ℝ) ^ 2) := by
  obtain ⟨A, hA, h⟩ := range_moment hK
  refine ⟨2 * A + 2 * (1 + |K 4|), by positivity, ?_⟩
  intro Ω _ P _ N M α hm t ht k
  have mG := prod_height_meas hm.1.1 hm.2.1 t k (Ω := Ω)
  have mH : Measurable (fun p : Ω × Profile ℝ => height (N p.1) (M p.1) t k 0) :=
    (height_meas t k).comp (((hm.1.1.comp measurable_fst).prodMk
      (hm.2.1.comp measurable_fst)).prodMk (measurable_const (a := (0 : Profile ℝ))))
  have mX : Measurable (fun p : Ω × Profile ℝ => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  let V : Ω × Profile ℝ → ℝ := fun p =>
    height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0 - p.2 k
  have mV : Measurable (fun p => V p ^ 2) := ((mG.sub mH).sub mX).pow_const 2
  have hle := h hm t ht k
  have iV : Integrable (fun p => V p ^ 2) (P.prod σ) := by
    refine ⟨mV.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have eV : (∫ p, V p ^ 2 ∂(P.prod σ)) ≤ A * (t:ℝ) ^ 5 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => sq_nonneg _)
      mV.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  obtain ⟨i0, l0⟩ := increment_sq hK 0 k
  have hae : (fun X : Profile ℝ => (X (0 + k) - X 0) ^ 2) =ᵐ[σ] fun X => X k ^ 2 :=
    h0.mono fun X hX => by simp only [hX, zero_add, sub_zero]
  have iX : Integrable (fun X : Profile ℝ => X k ^ 2) σ := i0.congr hae
  rw [integral_congr_ae hae] at l0
  have iX' : Integrable (fun p : Ω × Profile ℝ => p.2 k ^ 2) (P.prod σ) := iX.comp_snd P
  have eX : (∫ p : Ω × Profile ℝ, p.2 k ^ 2 ∂(P.prod σ)) = ∫ X, X k ^ 2 ∂σ := by
    rw [integral_fun_snd (fun X : Profile ℝ => X k ^ 2), probReal_univ, one_smul]
  have hR : Integrable (fun p : Ω × Profile ℝ => 2 * V p ^ 2 + 2 * p.2 k ^ 2) (P.prod σ) :=
    (iV.const_mul 2).add (iX'.const_mul 2)
  have hp : ∀ p : Ω × Profile ℝ,
      (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0) ^ 2 ≤
        2 * V p ^ 2 + 2 * p.2 k ^ 2 := fun p => by
    simp only [V]
    nlinarith [sq_nonneg (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0 -
      2 * p.2 k)]
  have hi : Integrable (fun p : Ω × Profile ℝ =>
      (height (N p.1) (M p.1) t k p.2 - height (N p.1) (M p.1) t k 0) ^ 2) (P.prod σ) :=
    hR.mono' ((mG.sub mH).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp p)
  refine ⟨hi, (integral_mono hi hR hp).trans ?_⟩
  rw [integral_add (iV.const_mul 2) (iX'.const_mul 2), integral_const_mul, integral_const_mul, eX]
  have ht5 : (1:ℝ) ≤ (t:ℝ) ^ 5 := one_le_pow₀ ht
  have hk2 := sq_nonneg (k:ℝ)
  have hK4 := abs_nonneg (K 4)
  nlinarith [mul_nonneg hA.le hk2, mul_nonneg hK4 (zero_le_one.trans ht5)]

end TetrominoDeposition.Cell.TwoProfiles
