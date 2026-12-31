/-
Le Chen. Approximate additivity of the second moments from a singleton offer. Book, Chapter
16. The comparison follows sections 32 and 38 of the all-sticky draft directed by James
Stephens.
-/
module

public import TetrominoDeposition.Gaussian.VarianceData
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ : Law} [IsProbabilityMeasure μ]

/-- Expand the increment from -i to j around the pinned origin. -/
private lemma energy_cross (hp : ProfileInput μ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hm : Integrable (fun X : Profile ℝ => X j * X (-(i : ℤ))) μ) :
    energy μ (i+j) - energy μ i - energy μ j =
      -(2 * ∫ X : Profile ℝ, X j * X (-(i : ℤ)) ∂μ) := by
  obtain ⟨hu,he⟩ := energy_negative hp i hi
  have hv := (energy_bounds hp).1 j hj
  have hd : (∫ X : Profile ℝ, (X j - X (-(i : ℤ)))^2 ∂μ) = energy μ (i+j) := by
    simpa only [Nat.cast_add,neg_add_cancel_left] using
      (energy_shift hp (-(i : ℤ)) (i+j) (by omega)).2
  have e (X : Profile ℝ) : (X j - X (-(i : ℤ)))^2 =
      (X j ^ 2 + X (-(i : ℤ)) ^ 2) - 2 * (X j * X (-(i : ℤ))) := by ring
  rw [← hd,← he]
  unfold energy
  simp_rw [e]
  have hs : Integrable (fun X : Profile ℝ => X j ^ 2 + X (-(i : ℤ)) ^ 2) μ := hv.add hu
  rw [integral_sub hs (hm.const_mul 2),integral_add hv hu,integral_const_mul]
  ring

lemma energy_approx {δ : ℝ} (hp : ProfileInput μ) (hm : Mixed μ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      |energy μ (i+j) - energy μ i - energy μ j| ≤ C * ((i : ℝ)+j) ^ (1-δ) := by
  obtain ⟨C,hC,h⟩ := hm
  refine ⟨2*C,mul_pos zero_lt_two hC,?_⟩
  intro i j hi hj
  let I : Finset ℤ := {-(i : ℤ)}
  have hI : I.Nonempty := Finset.singleton_nonempty _
  have hs : I ⊆ Finset.Icc (-((i+j : ℕ) : ℤ)) 0 := by
    intro x hx
    have he : x = -(i : ℤ) := Finset.mem_singleton.mp hx
    exact Finset.mem_Icc.mpr (by omega)
  have he : offered I hI (fun _ => 0) = (fun X : Profile ℝ => X (-(i : ℤ))) := by
    funext X
    simp only [offered,I,Finset.sup'_singleton,add_zero]
  obtain ⟨hmix,hb⟩ := h (i+j) j hj (Nat.le_add_left _ _) I hI hs (fun _ => 0)
  rw [he] at hmix hb
  rw [Nat.cast_add] at hb
  rw [energy_cross hp hi hj hmix,abs_neg,abs_mul,abs_of_pos (zero_lt_two : (0 : ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

end TetrominoDeposition.Gaussian
