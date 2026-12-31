/-
Le Chen. Smoothing the maximum of finitely many offers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {I : Finset ℤ} {τ : ℝ}

def smooth (I : Finset ℤ) (τ : ℝ) (z : ℤ → ℝ) :=
  τ * Real.log (∑ i ∈ I, Real.exp (z i / τ))

lemma sum_exp_pos (hI : I.Nonempty) (z : ℤ → ℝ) :
    0 < ∑ i ∈ I, Real.exp (z i / τ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hI

lemma smooth_add (hI : I.Nonempty) (hτ : 0 < τ) (z : ℤ → ℝ) (c : ℝ) :
    smooth I τ (fun i => c + z i) = c + smooth I τ z := by
  unfold smooth
  simp only [add_div,Real.exp_add,← Finset.mul_sum]
  rw [Real.log_mul (Real.exp_pos _).ne' (sum_exp_pos hI z).ne',Real.log_exp,mul_add,
    mul_div_cancel₀ _ hτ.ne']

lemma smooth_bounds (hI : I.Nonempty) (hτ : 0 < τ) (z : ℤ → ℝ) :
    I.sup' hI z ≤ smooth I τ z ∧
    smooth I τ z ≤ I.sup' hI z + τ * Real.log I.card := by
  let u := I.sup' hI z
  let w (i : ℤ) := Real.exp (z i / τ)
  have hn : (0 : ℝ) < I.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hlo : Real.exp (u / τ) ≤ ∑ i ∈ I, w i := by
    obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' hI z
    unfold u
    rw [e]
    exact Finset.single_le_sum (f := w) (fun _ _ => (Real.exp_pos _).le) hi
  have hhi : (∑ i ∈ I, w i) ≤ (I.card : ℝ) * Real.exp (u / τ) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (Finset.le_sup' z hi) hτ.le)
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hlo) hτ.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi) hτ.le
  rw [Real.log_exp,mul_div_cancel₀ _ hτ.ne'] at h₁
  rw [Real.log_mul hn.ne' (Real.exp_pos _).ne',Real.log_exp,mul_add,
    mul_div_cancel₀ _ hτ.ne',add_comm] at h₂
  exact ⟨h₁,h₂⟩

end TetrominoDeposition.Gaussian
