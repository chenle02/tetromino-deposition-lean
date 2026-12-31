/-
Le Chen. A2 (AffineEnds), part 7: exponential tails give small stop-loss
expectations. Any f, measurable or not; the tail sets enter through their
measurable hulls.
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Speed.Rays.Ends

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
lemma excess_le_tsum (f : α → ℝ) {K : ℝ} (hK : 0 < K) (j₀ : ℕ) (A : ℕ → Set α)
    (hA : ∀ i : ℕ, {x | K * ((j₀ : ℝ) + i) < f x} ⊆ A i) (x : α) :
    ENNReal.ofReal (max (f x - K * j₀) 0) ≤
      ∑' i : ℕ, (A i).indicator (fun _ => ENNReal.ofReal K) x := by
  rcases le_or_gt (f x - K * j₀) 0 with h | h
  · simp [max_eq_right h]
  set y := f x - K * j₀
  set n := ⌈y / K⌉₊
  have hmem : ∀ i ∈ Finset.range n, x ∈ A i := by
    intro i hi
    apply hA i
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    have hn : (n : ℝ) < y / K + 1 := Nat.ceil_lt_add_one (div_nonneg h.le hK.le)
    have : (i : ℝ) < y / K := by linarith
    have : K * i < y := by rwa [lt_div_iff₀ hK, mul_comm] at this
    show K * ((j₀ : ℝ) + i) < f x
    simp only [y] at this; linarith
  calc ENNReal.ofReal (max (f x - K * j₀) 0) = ENNReal.ofReal y := by rw [max_eq_left h.le]
    _ ≤ ENNReal.ofReal (n * K) := by
        apply ENNReal.ofReal_le_ofReal
        have := Nat.le_ceil (y / K)
        rwa [div_le_iff₀ hK] at this
    _ = ∑ i ∈ Finset.range n, (A i).indicator (fun _ => ENNReal.ofReal K) x := by
        rw [Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (hmem i hi) _,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ _ := sum_le_tsum _

lemma stop_loss (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) {K C c : ℝ} (hK : 0 < K)
    (hC : 0 ≤ C) (hc : 0 < c) (j₀ : ℕ) (hj₀ : 1 ≤ j₀)
    (htail : ∀ z : ℝ, 1 ≤ z → μ.real {x | K * z < f x} ≤ C * Real.exp (-(c * z))) :
    ∫⁻ x, ENNReal.ofReal (max (f x - K * j₀) 0) ∂μ ≤
      ENNReal.ofReal (K * C * Real.exp (-(c * j₀)) / (1 - Real.exp (-c))) := by
  set A : ℕ → Set α := fun i => toMeasurable μ {x | K * ((j₀ : ℝ) + i) < f x}
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  calc ∫⁻ x, ENNReal.ofReal (max (f x - K * j₀) 0) ∂μ
      ≤ ∫⁻ x, ∑' i : ℕ, (A i).indicator (fun _ => ENNReal.ofReal K) x ∂μ :=
        lintegral_mono fun x => excess_le_tsum f hK j₀ A (fun i => subset_toMeasurable _ _) x
    _ = ∑' i : ℕ, ENNReal.ofReal K * μ (A i) := by
        rw [lintegral_tsum fun i => (measurable_const.indicator
          (measurableSet_toMeasurable _ _)).aemeasurable]
        congr 1; funext i
        rw [lintegral_indicator_const (measurableSet_toMeasurable _ _)]
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (K * C * Real.exp (-(c * j₀))) *
          ENNReal.ofReal (Real.exp (-c)) ^ i := by
        refine tsum_le_tsum (fun i => ?_)
        rw [measure_toMeasurable, ← MeasureTheory.ofReal_measureReal]
        have hz : (1 : ℝ) ≤ (j₀ : ℝ) + i := by
          have : (1 : ℝ) ≤ j₀ := by exact_mod_cast hj₀
          linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
        have ht := htail _ hz
        rw [← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have he : Real.exp (-(c * ((j₀ : ℝ) + i))) = Real.exp (-(c * j₀)) * Real.exp (-c) ^ i := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
        rw [he] at ht
        calc K * μ.real {x | K * ((j₀ : ℝ) + i) < f x}
            ≤ K * (C * (Real.exp (-(c * j₀)) * Real.exp (-c) ^ i)) :=
              mul_le_mul_of_nonneg_left ht hK.le
          _ = _ := by ring
    _ = ENNReal.ofReal (K * C * Real.exp (-(c * j₀))) * (1 - ENNReal.ofReal (Real.exp (-c)))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (K * C * Real.exp (-(c * j₀)) / (1 - Real.exp (-c))) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0,
          ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
          div_eq_mul_inv]

/-- The stop-loss bound can be made as small as wanted by the choice of j₀. -/
lemma stop_small {K C c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ K * C * Real.exp (-(c * j₀)) / (1 - Real.exp (-c)) ≤ ε := by
  have hlim : Tendsto (fun j : ℕ => K * C * Real.exp (-(c * j)) / (1 - Real.exp (-c)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => Real.exp (-(c * j))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    simpa using (h1.const_mul (K * C)).div_const (1 - Real.exp (-c))
  obtain ⟨j, hj1, hj⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (ge_mem_nhds hε))).exists
  exact ⟨j, hj1, hj⟩

end TetrominoDeposition.Speed.Rays.Ends
