/-
Le Chen. Undo smoothing and return to the original height units. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutMean
public import TetrominoDeposition.Gaussian.MeanBudget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ] {I : Finset ℤ} {n : ℕ} {τ : ℝ}

lemma offered_div (hI : I.Nonempty) (f : ℤ → ℝ) (X : Profile ℝ) {s : ℝ} (hs : 0 < s) :
    offered I hI f X / s = I.sup' hI fun i => X i / s + f i / s := by
  unfold offered
  apply le_antisymm
  · obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' hI (fun j => X j + f j)
    rw [e,add_div]
    exact Finset.le_sup' (fun j => X j / s + f j / s) hi
  rw [Finset.sup'_le_iff]
  intro i hi
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Finset.le_sup' (fun j => X j + f j) hi) hs.le

lemma remove_smooth (hi : ∀ i, Integrable (fun X : Profile ℝ => X i) μ)
    (hn : 1 ≤ n) (ht : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) :
    |(∫ X, offered I hI f X ∂μ) -
      (∫ X, smoothScore n τ I (fun i => f i / Real.sqrt n) X ∂μ) * Real.sqrt n| ≤
      τ * Real.log I.card * Real.sqrt n := by
  let s := Real.sqrt n
  let g := fun i => f i / s
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hj := smoothScore_integrable hi ht hI n g
  rw [← integral_mul_const]
  refine MeanBudget.compare ?_ (offered_integrable hI f hi) (hj.mul_const s)
  refine MeanBudget.of_bound (g := fun _ => τ * Real.log I.card * s)
    (integrable_const _) (by simp [s]) (Filter.Eventually.of_forall fun X => ?_)
  let M := smoothScore n τ I g X
  have h : offered I hI f X / s ≤ M ∧ M ≤ offered I hI f X / s + τ * Real.log I.card := by
    rw [offered_div hI f X hs]
    exact smooth_bounds hI ht _
  have h₁ := (div_le_iff₀ hs).mp h.1
  have h₂ := mul_le_mul_of_nonneg_right h.2 hs.le
  rw [add_mul,div_mul_cancel₀ _ hs.ne'] at h₂
  change |offered I hI f X - M*s| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith only [h₂]

end TetrominoDeposition.Gaussian
