/-
Le Chen. A deterministic clipping inequality and its integral. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p L g u : ℝ}

omit [MeasurableSpace Ω] in
/-- At a large gain use its higher moment. At a small gain an error
requires a strict loss, for which the exit event suffices. -/
lemma clip_point (hp : 0 < p) (hL : 0 < L) (hu : u ≤ g)
    (s : Set Ω) (w : Ω) (hs : w ∉ s → u = g) :
    (g - max u (-L))^2 ≤ (4 / L^p) * |g|^(p+2) +
      s.indicator (fun _ => 4 * L^2) w := by
  have hb : |g - max u (-L)| ≤ |g| + L := by
    rw [abs_le]
    have h₁ := le_abs_self g
    have h₂ := neg_le_abs g
    constructor
    · rcases le_total u (-L) with h | h
      · rw [max_eq_right h]
        linarith
      rw [max_eq_left h]
      linarith [abs_nonneg g]
    · linarith [le_max_right u (-L)]
  by_cases h : |g| ≤ L
  · by_cases hw : w ∈ s
    · rw [indicator_of_mem hw]
      have hh : |g - max u (-L)| ≤ 2 * L := by linarith
      apply le_add_of_nonneg_of_le (by positivity)
      nlinarith only [sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2]
    · rw [indicator_of_notMem hw, hs hw, max_eq_left (abs_le.mp h).1, sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
  have hlg := (not_le.mp h).le
  have hh : |g - max u (-L)| ≤ 2 * |g| := by linarith
  have h₀ : (g - max u (-L))^2 ≤ 4 * |g|^2 := by
    nlinarith only [sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2]
  apply h₀.trans
  apply le_add_of_le_of_nonneg _ (indicator_nonneg (fun _ _ => by positivity) _)
  rw [Real.rpow_add (hL.trans_le hlg), Real.rpow_two, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hL.le hlg hp.le)
    (sq_nonneg |g|)]

/-- The exit set need not be measurable. Enlarge it to a measurable
superset with the same outer probability. -/
lemma clip_integral {f v : Ω → ℝ} {s : Set Ω} (hp : 0 < p) (hL : 0 < L)
    (hf : AEMeasurable f μ) (hv : AEMeasurable v μ)
    (hi : Integrable (fun w => |f w| ^ (p+2)) μ)
    (hs : ∀ᵐ w ∂μ, v w ≤ f w ∧ (w ∉ s → v w = f w)) :
    Integrable (fun w => (f w - max (v w) (-L))^2) μ ∧
      (∫ w, (f w - max (v w) (-L))^2 ∂μ) ≤
        (4 / L^p) * (∫ w, |f w| ^ (p+2) ∂μ) + μ.real s * (4 * L^2) := by
  have ht := measurableSet_toMeasurable μ s
  let a := fun w => (4 / L^p) * |f w|^(p+2)
  let b := (toMeasurable μ s).indicator (fun _ => 4 * L^2)
  have ha : Integrable a μ := hi.const_mul _
  have hb : Integrable b μ := (integrable_const _).indicator ht
  have h : ∀ᵐ w ∂μ, (f w - max (v w) (-L))^2 ≤ a w + b w := by
    filter_upwards [hs] with w hw
    exact clip_point hp hL hw.1 _ w (fun hn => hw.2 (fun hw' => hn (subset_toMeasurable μ s hw')))
  have hg : Integrable (fun w => (f w - max (v w) (-L))^2) μ := by
    refine (ha.add hb).mono' ((hf.sub (hv.max aemeasurable_const)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [h] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hw
  refine ⟨hg, (integral_mono_ae hg (ha.add hb) h).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ha hb]
  unfold a b
  rw [integral_const_mul, integral_indicator_const _ ht, smul_eq_mul]
  simp only [Measure.real, measure_toMeasurable]

end TetrominoDeposition.Endgame.Curvature
