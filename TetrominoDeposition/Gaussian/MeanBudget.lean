/-
Le Chen. Adding Taylor estimates before taking the last expectation. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.BlockTarget
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f g : Ω → ℝ} {a b : ℝ}

/-- A signed term with controlled mean and a pointwise error with
integrable majorant. This keeps cancellations when summing over steps. -/
def MeanBudget (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop :=
  ∃ L E : Ω → ℝ, Integrable L μ ∧ Integrable E μ ∧
    |∫ w, L w ∂μ| + (∫ w, E w ∂μ) ≤ a ∧ ∀ᵐ w ∂μ, |f w - L w| ≤ E w

lemma MeanBudget.of_bound (hi : Integrable g μ) (hb : (∫ w, g w ∂μ) ≤ a)
    (he : ∀ᵐ w ∂μ, |f w| ≤ g w) : MeanBudget μ f a := by
  refine ⟨fun _ => 0,g,integrable_zero _ _ _,hi,?_,?_⟩
  · simpa using hb
  · simpa using he

lemma MeanBudget.congr (hf : MeanBudget μ f a) (he : f =ᵐ[μ] g) (hab : a ≤ b) :
    MeanBudget μ g b := by
  obtain ⟨L,E,hl,hi,hb,h⟩ := hf
  refine ⟨L,E,hl,hi,hb.trans hab,?_⟩
  filter_upwards [he,h] with w hw h'
  rwa [← hw]

lemma MeanBudget.add (hf : MeanBudget μ f a) (hg : MeanBudget μ g b) :
    MeanBudget μ (fun w => f w + g w) (a+b) := by
  obtain ⟨L,E,hl,hi,hb,h⟩ := hf
  obtain ⟨M,F,hm,hj,hc,k⟩ := hg
  refine ⟨fun w => L w + M w, fun w => E w + F w,hl.add hm,hi.add hj,?_,?_⟩
  · rw [integral_add hl hm,integral_add hi hj]
    linarith only [hb,hc,abs_add_le (∫ w, L w ∂μ) (∫ w, M w ∂μ)]
  filter_upwards [h,k] with w hw kw
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hw kw)

lemma budget_sum {m : ℕ} {F : ℕ → Ω → ℝ}
    (h : ∀ j < m, MeanBudget μ (F j) a) :
    MeanBudget μ (fun w => ∑ j ∈ Finset.range m, F j w) (m*a) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul]
    exact MeanBudget.of_bound (g := fun _ => 0) (integrable_zero _ _ _) (by simp) (by simp)
  | succ m ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih fun j hj => h j (by omega)).add (h m (by omega))

lemma MeanBudget.compare (h : MeanBudget μ (fun w => f w - g w) a)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ w, f w ∂μ) - (∫ w, g w ∂μ)| ≤ a := by
  obtain ⟨L,E,hl,hi,hb,he⟩ := h
  have hh : ‖∫ w, (f w - g w) - L w ∂μ‖ ≤ ∫ w, E w ∂μ :=
    norm_integral_le_of_norm_le hi (by simpa only [Real.norm_eq_abs] using he)
  rw [Real.norm_eq_abs,integral_sub (f := fun w => f w - g w) (hf.sub hg) hl,integral_sub hf hg] at hh
  exact abs_le.mpr (by constructor <;> linarith only [hb,(abs_le.mp hh).1,
    (abs_le.mp hh).2,le_abs_self (∫ w, L w ∂μ),neg_le_abs (∫ w, L w ∂μ)])

end TetrominoDeposition.Gaussian
