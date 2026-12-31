/-
Le Chen. Second moments from the anchored profile and its translated increments. Book, Chapter
16. The comparison follows sections 32 and 38 of the all-sticky draft directed by James
Stephens.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

def energy (μ : Law) (l : ℕ) := ∫ X : Profile ℝ, X l ^ 2 ∂μ

variable {μ : Law} [IsProbabilityMeasure μ]

/-- The fourth moment gives integrability. Apply nonnegativity of
variance to the absolute value to retain the lower bound. -/
lemma energy_bounds (hp : ProfileInput μ) :
    (∀ l : ℕ, 1 ≤ l → Integrable (fun X : Profile ℝ => X l ^ 2) μ) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 1 ≤ l → c * (l : ℝ) ≤ energy μ l := by
  obtain ⟨c,C,hc,_,h⟩ := hp.2.2.2
  have hi (l : ℕ) (hl : 1 ≤ l) : Integrable (fun X : Profile ℝ => X l ^ 2) μ := by
    have ho := ((h l hl).2 0).1
    have hm : Measurable (fun X : Profile ℝ => X l ^ 2) :=
      (measurable_pi_apply (l : ℤ)).pow_const (2 : ℕ)
    refine ((integrable_const (1 : ℝ)).add ho).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hp.1] with X hx
    have hr : (l : ℤ) ∈ radius l := Finset.mem_Icc.mpr (by omega)
    have hd : |X (0 + (l : ℤ)) - X 0| ≤ oscillation l 0 X :=
      Finset.le_sup' (fun i : ℤ => |X (0+i) - X 0|) hr
    rw [zero_add,hx,sub_zero] at hd
    have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change _ ≤ 1 + oscillation l 0 X ^ 4
    refine hs.trans ?_
    nlinarith only [sq_nonneg (oscillation l 0 X ^ 2 - 1),sq_nonneg (oscillation l 0 X)]
  refine ⟨hi,c^2,sq_pos_of_pos hc,?_⟩
  intro l hl
  have h2 : MemLp (fun X : Profile ℝ => |X l|) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hp.2.1 (l : ℤ)).1.abs.aestronglyMeasurable).mpr ?_
    simpa only [sq_abs] using hi l hl
  have hv := variance_nonneg (fun X : Profile ℝ => |X l|) μ
  rw [variance_eq_sub h2] at hv
  change 0 ≤ (∫ X : Profile ℝ, |X l|^2 ∂μ) - (∫ X : Profile ℝ, |X l| ∂μ)^2 at hv
  simp only [sq_abs] at hv
  rw [← Real.sq_sqrt (Nat.cast_nonneg l),← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg hc.le (Real.sqrt_nonneg _)) (h l hl).1 2).trans
    (sub_nonneg.mp hv)

/-- Every forward increment of length l has the same second moment. -/
lemma energy_shift (hp : ProfileInput μ) (x : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    Integrable (fun X : Profile ℝ => (X (x+l) - X x)^2) μ ∧
    (∫ X : Profile ℝ, (X (x+l) - X x)^2 ∂μ) = energy μ l := by
  have hT : HasLaw (fun (X : Profile ℝ) (i : ℤ) => X (x+i) - X x) μ μ := by
    refine ⟨Measurable.aemeasurable ?_,hp.2.2.1 x⟩
    exact Measurable.of_eval fun i => (measurable_pi_apply (x+i)).sub (measurable_pi_apply x)
  have hi := (energy_bounds hp).1 l hl
  exact ⟨hT.integrable_comp hi,hT.integral_comp hi.aestronglyMeasurable⟩

lemma energy_negative (hp : ProfileInput μ) (i : ℕ) (hi : 1 ≤ i) :
    Integrable (fun X : Profile ℝ => X (-(i : ℤ)) ^ 2) μ ∧
    (∫ X : Profile ℝ, X (-(i : ℤ)) ^ 2 ∂μ) = energy μ i := by
  obtain ⟨hu,he⟩ := energy_shift hp (-(i : ℤ)) i hi
  have ha : (fun X : Profile ℝ => (X (-(i : ℤ)+i) - X (-(i : ℤ)))^2) =ᵐ[μ]
      (fun X : Profile ℝ => X (-(i : ℤ))^2) := by
    filter_upwards [hp.1] with X hx
    simp only [neg_add_cancel,hx,zero_sub,neg_sq]
  exact ⟨hu.congr ha,(integral_congr_ae ha).symm.trans he⟩

end TetrominoDeposition.Gaussian
