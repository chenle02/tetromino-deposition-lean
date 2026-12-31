/-
Le Chen. The telescoping sum of the decomposition, centred term by term, and the choice of S
with B ≥ 1. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ColourMoment.Target
public import TetrominoDeposition.Ring.ConditionalBox.Target
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.EarlyUpper

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma mean_integrable {L : ℕ} [NeZero L] {Z : ZMod L → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 4 P) :
    Integrable (fun ω => mean (fun i => Z i ω)) P := by
  simp only [mean]
  exact (integrable_finsetSum _ fun i _ => (hZ i).integrable (by norm_num)).div_const _

/-- If Y = c + Σₙ mean(Zₙ), then Y − E Y is the sum of the centred term means. -/
lemma centred_sum {L : ℕ} [NeZero L] (n : ℕ) (Z : ℕ → ZMod L → Ω → ℝ)
    (hZ : ∀ k i, MemLp (Z k i) 4 P) (Y : Ω → ℝ) (c : ℝ)
    (hY : ∀ ω, Y ω = c + ∑ k ∈ Finset.range n, mean (fun i => Z k i ω)) :
    (fun ω => Y ω - ∫ ξ, Y ξ ∂P) =
      ∑ k ∈ Finset.range n,
        fun ω => mean (fun i => Z k i ω) - ∫ ξ, mean (fun i => Z k i ξ) ∂P := by
  have hY' : Y = fun ω => c + ∑ k ∈ Finset.range n, mean (fun i => Z k i ω) := funext hY
  have hint : (∫ ξ, Y ξ ∂P) = c + ∑ k ∈ Finset.range n, ∫ ξ, mean (fun i => Z k i ξ) ∂P := by
    rw [hY', integral_add (integrable_const _)
      (integrable_finsetSum _ fun k _ => mean_integrable (hZ k)), integral_const,
      integral_finsetSum _ fun k _ => mean_integrable (hZ k)]
    simp
  funext ω
  rw [Finset.sum_apply, hint, hY ω, Finset.sum_sub_distrib]
  ring

/-- By the first ratios B grows: from some S ≥ t₀ on, B ≥ 1. -/
lemma grows {B : ℝ → ℝ} {t₀ a R : ℝ} (hr : Box.firstRatios B t₀ a R) :
    ∃ S, t₀ ≤ S ∧ ∀ s, S ≤ s → 1 ≤ B s := by
  obtain ⟨ht₀, ha, hR, hpos, -, hrat⟩ := hr
  have hb₀ := hpos t₀ le_rfl
  have ht0 : 0 < t₀ := by linarith
  set q := (R / B t₀) ^ a⁻¹ with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_nonneg (by linarith) hb₀.le) _
  refine ⟨max t₀ (t₀ * q), le_max_left _ _, fun s hs => ?_⟩
  have hs₀ : t₀ ≤ s := (le_max_left _ _).trans hs
  have hsq : q ≤ s / t₀ := by
    rw [le_div_iff₀ ht0, mul_comm]; exact (le_max_right _ _).trans hs
  have hpow : R / B t₀ ≤ (s / t₀) ^ a := by
    calc R / B t₀ = q ^ a := by
          rw [hq, Real.rpow_inv_rpow (div_nonneg (by linarith) hb₀.le) ha.ne']
      _ ≤ (s / t₀) ^ a := Real.rpow_le_rpow hq0 hsq ha.le
  have h1 := (hrat t₀ s le_rfl hs₀).1
  rw [div_le_div_iff₀ (by linarith) hb₀] at h1
  have h2 : R / B t₀ * B t₀ = R := div_mul_cancel₀ R hb₀.ne'
  nlinarith [mul_le_mul_of_nonneg_right hpow hb₀.le]

end TetrominoDeposition.Ring.EarlyUpper
