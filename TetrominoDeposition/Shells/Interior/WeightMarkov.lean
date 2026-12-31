/-
Le Chen. The Markov estimate for an exceptional set of pairs. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Weights
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open MeasureTheory Filter

lemma weight_markov (L R : Label) {k : ℕ} {a b c d : ℝ} {J : Set ℤ}
    (hk : 0 < k) (hl : L.Fits a b J k) (hr : R.Fits c d J k)
    {μ : Measure AxisZ} [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    (E : Fin L.1 × Fin R.1 → Set AxisZ) (hm : ∀ i, MeasurableSet (E i))
    (he : ∀ i, μ.real (E i) ≤ δ/(2*(k:ℝ)*k)) :
    μ.real {X | 1/2 ≤ ∑ i, (E i).indicator (fun _ => weights L R i) X} ≤ δ := by
  let f := fun i => (E i).indicator (fun _ => weights L R i)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (f i) μ :=
    (integrable_const _).indicator (hm i)
  have hw := weights_nonneg hl hr
  have hn : 0 ≤ᵐ[μ] (fun X => ∑ i, f i X) :=
    Eventually.of_forall fun X => Finset.sum_nonneg fun i _ =>
      indicator_nonneg (fun _ _ => hw i) _
  have hu := mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) (1/2)
  have hs (i) : (∫ X, f i X ∂μ) ≤ δ/(2*(k:ℝ)*k) * weights L R i := by
    unfold f
    rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he i) (hw i)
  rw [integral_finsetSum _ hi] at hu
  have hub := hu.trans (Finset.sum_le_sum fun i _ => hs i)
  rw [← Finset.mul_sum] at hub
  have hsmall := hub.trans (mul_le_mul_of_nonneg_left (weights_total hk hl hr).le
    (by positivity))
  have heq : δ/(2*(k:ℝ)*k) * (k*k) = δ/2 := by field_simp
  rw [heq] at hsmall
  change μ.real {X | 1/2 ≤ ∑ i, f i X} ≤ δ
  linarith only [hsmall]

end TetrominoDeposition.Shells.Interior
