/-
Le Chen. Unit A3 AffineCombination: pure pointwise `max` bounds, a generic
integral estimate for `∫ max (-f) 0` from a lower bound on `f` on a measurable
set `S`, and the identity `∫ |f| = 2 * ∫ max (-f) 0` when `∫ f = 0`. All steps
use global probability integrals and indicator functions on `P`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.SmallMix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma max_zero_eq_a3 (y : ℝ) : max y 0 = (y + |y|) / 2 := by
  by_cases h : 0 ≤ y
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · have hy : y ≤ 0 := le_of_not_ge h
    rw [max_eq_right hy, abs_of_nonpos hy]
    ring

lemma int_max_of {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) :
    Integrable (fun x => max (g x) 0) μ := by
  have hfun : (fun x => max (g x) 0) = (fun x => (g x + |g x|) / 2) :=
    funext (fun x => max_zero_eq_a3 (g x))
  rw [hfun]
  have hsum : Integrable (fun x => g x + |g x|) μ := hg.add hg.abs
  exact hsum.div_const 2

lemma max_neg_le_add_abs {f E δ : ℝ} (hf : -δ - E ≤ f) (hδ : 0 ≤ δ) :
    max (-f) 0 ≤ δ + |E| := by
  apply max_le
  · have h := le_abs_self E
    linarith only [hf, h]
  · have h := abs_nonneg E
    linarith only [h, hδ]

lemma max_neg_le_base_add_excess {f M : ℝ} (hM : 0 ≤ M) :
    max (-f) 0 ≤ M + max (-f - M) 0 := by
  apply max_le
  · by_cases h : 0 ≤ -f - M
    · rw [max_eq_left h]
      linarith only [hM]
    · have h' : -f - M ≤ 0 := le_of_not_ge h
      rw [max_eq_right h']
      linarith only [h']
  · have h0 : (0 : ℝ) ≤ max (-f - M) 0 := le_max_right _ _
    linarith only [hM, h0]

lemma max_mono_arg {x y : ℝ} (h : x ≤ y) : max x 0 ≤ max y 0 := by
  apply max_le
  · exact le_trans h (le_max_left y 0)
  · exact le_max_right y 0

lemma max_combo_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
  apply max_le
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left x 0) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_left y 0) hb
    linarith only [h1, h2]
  · have hx0 : (0 : ℝ) ≤ max x 0 := le_max_right _ _
    have hy0 : (0 : ℝ) ≤ max y 0 := le_max_right _ _
    exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)

lemma mix_excess_pointwise {w1 w2 Y1 Y2 M1 M2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    max (-(w1 * Y1 + w2 * Y2) - (w1 * M1 + w2 * M2)) 0 ≤
      w1 * max (-Y1 - M1) 0 + w2 * max (-Y2 - M2) 0 := by
  have harg : -(w1 * Y1 + w2 * Y2) - (w1 * M1 + w2 * M2) =
      w1 * (-Y1 - M1) + w2 * (-Y2 - M2) := by ring
  rw [harg]
  exact max_combo_le hw1 hw2

lemma neg_part_int_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f Ef : α → ℝ} {S : Set α} {δ M : ℝ}
    (hf : Integrable f μ) (hEf : Integrable Ef μ) (hS : MeasurableSet S)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂μ, x ∈ S → -δ - Ef x ≤ f x) :
    ∫ x, max (-f x) 0 ∂μ ≤
      (δ + ∫ x, |Ef x| ∂μ) + (M * μ.real Sᶜ + ∫ x, max (-f x - M) 0 ∂μ) := by
  have hB1_int : Integrable (fun x => δ + |Ef x|) μ := (integrable_const δ).add hEf.abs
  have hFneg_int : Integrable (fun x => max (-f x) 0) μ :=
    int_max_of (g := fun x => -f x) hf.neg
  have hUex_g : Integrable (fun x => -f x - M) μ := hf.neg.sub (integrable_const M)
  have hUex_int : Integrable (fun x => max (-f x - M) 0) μ := int_max_of hUex_g
  have hI1 : Integrable (S.indicator (fun x => δ + |Ef x|)) μ := hB1_int.indicator hS
  have hI2 : Integrable (Sᶜ.indicator (fun _ => M)) μ := (integrable_const M).indicator hS.compl
  have hR_int : Integrable (fun x =>
      S.indicator (fun x => δ + |Ef x|) x + (Sᶜ.indicator (fun _ => M) x + max (-f x - M) 0)) μ :=
    hI1.add (hI2.add hUex_int)
  have hpoint : ∀ᵐ x ∂μ, max (-f x) 0 ≤
      S.indicator (fun x => δ + |Ef x|) x + (Sᶜ.indicator (fun _ => M) x + max (-f x - M) 0) := by
    filter_upwards [hbound] with x hx
    have hU0 : (0 : ℝ) ≤ max (-f x - M) 0 := le_max_right _ _
    by_cases hmem : x ∈ S
    · have h1 := max_neg_le_add_abs (hx hmem) hδ
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_notMem (by simp [hmem] : x ∉ Sᶜ)]
      linarith only [h1, hU0]
    · have h2 := max_neg_le_base_add_excess (f := f x) (M := M) hM
      simp only [Set.indicator_of_notMem hmem, Set.indicator_of_mem (by simp [hmem] : x ∈ Sᶜ)]
      linarith only [h2]
  have hmono := integral_mono_ae hFneg_int hR_int hpoint
  have e1 : ∫ x, (S.indicator (fun x => δ + |Ef x|) x +
        (Sᶜ.indicator (fun _ => M) x + max (-f x - M) 0)) ∂μ =
      (∫ x, S.indicator (fun x => δ + |Ef x|) x ∂μ) +
        (∫ x, Sᶜ.indicator (fun _ => M) x + max (-f x - M) 0 ∂μ) :=
    integral_add hI1 (hI2.add hUex_int)
  have e2 : (∫ x, Sᶜ.indicator (fun _ => M) x + max (-f x - M) 0 ∂μ) =
      (∫ x, Sᶜ.indicator (fun _ => M) x ∂μ) + ∫ x, max (-f x - M) 0 ∂μ :=
    integral_add hI2 hUex_int
  have hB1nn : ∀ x, (0 : ℝ) ≤ δ + |Ef x| := fun x => add_nonneg hδ (abs_nonneg _)
  have hi1_le : (∫ x, S.indicator (fun x => δ + |Ef x|) x ∂μ) ≤
      δ + ∫ x, |Ef x| ∂μ := by
    have hle1 : ∀ᵐ x ∂μ, S.indicator (fun x => δ + |Ef x|) x ≤ δ + |Ef x| := by
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ S
      · exact le_of_eq (Set.indicator_of_mem hx _)
      · exact le_trans (le_of_eq (Set.indicator_of_notMem hx _)) (hB1nn x)
    have hm := integral_mono_ae hI1 hB1_int hle1
    have ea : (∫ x, δ + |Ef x| ∂μ) =
        (∫ _x : α, δ ∂μ) + ∫ x, |Ef x| ∂μ :=
      integral_add (integrable_const δ) hEf.abs
    have ec : (∫ _x : α, δ ∂μ) = δ := by
      simp [probReal_univ]
    calc (∫ x, S.indicator (fun x => δ + |Ef x|) x ∂μ) ≤ ∫ x, δ + |Ef x| ∂μ := hm
      _ = (∫ _x : α, δ ∂μ) + ∫ x, |Ef x| ∂μ := ea
      _ = δ + ∫ x, |Ef x| ∂μ := by rw [ec]
  have hi2_eq : (∫ x, Sᶜ.indicator (fun _ => M) x ∂μ) = μ.real Sᶜ * M := by
    rw [integral_indicator hS.compl, setIntegral_const, smul_eq_mul]
  linarith only [hmono, e1, e2, hi1_le, hi2_eq]

lemma int_abs_eq_two_neg_part {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0) :
    ∫ x, |f x| ∂μ = 2 * ∫ x, max (-f x) 0 ∂μ := by
  have hfun : (fun x => |f x|) = (fun x => f x + 2 * max (-f x) 0) := by
    funext x
    by_cases h : 0 ≤ f x
    · rw [abs_of_nonneg h, max_eq_right (by linarith only [h] : -f x ≤ 0)]
      ring
    · have h' : f x ≤ 0 := le_of_not_ge h
      rw [abs_of_nonpos h', max_eq_left (by linarith only [h'] : (0 : ℝ) ≤ -f x)]
      ring
  have hneg_int : Integrable (fun x => max (-f x) 0) μ :=
    int_max_of (g := fun x => -f x) hf.neg
  have h2int : Integrable (fun x => 2 * max (-f x) 0) μ := hneg_int.const_mul 2
  have ea : (∫ x, f x + 2 * max (-f x) 0 ∂μ) =
      (∫ x, f x ∂μ) + ∫ x, 2 * max (-f x) 0 ∂μ :=
    integral_add hf h2int
  have em : (∫ x, 2 * max (-f x) 0 ∂μ) = 2 * ∫ x, max (-f x) 0 ∂μ :=
    integral_const_mul 2 (fun x => max (-f x) 0)
  calc ∫ x, |f x| ∂μ = ∫ x, f x + 2 * max (-f x) 0 ∂μ := by rw [hfun]
    _ = (∫ x, f x ∂μ) + ∫ x, 2 * max (-f x) 0 ∂μ := ea
    _ = 2 * ∫ x, max (-f x) 0 ∂μ := by rw [em, hzero, zero_add]

end A3
end Rays
end TetrominoDeposition.Speed
