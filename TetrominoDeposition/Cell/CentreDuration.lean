/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.MeanDuration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma shifted_mean {m : ℝ → ℝ} (h : ∀ {x y}, 0 ≤ x → x ≤ y → m y - m x ≤ D * (y-x))
    (hd : 0 ≤ D) (ha : 0 < 1+D*θ) (ht : 0 ≤ t) :
    θ * (m ((1+D*θ)*t) - m t) ≤ D^2 * θ^2 * t := by
  rcases le_total 0 θ with he | he
  · have hh : t ≤ (1+D*θ)*t := by linarith [mul_nonneg (mul_nonneg hd he) ht]
    linarith [mul_le_mul_of_nonneg_left (h ht hh) he]
  · have hh : (1+D*θ)*t ≤ t := by
      linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd he) ht]
    linarith [mul_le_mul_of_nonneg_left (h (mul_nonneg ha.le ht) hh) (neg_nonneg.mpr he)]

lemma duration_change (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hu : |u| ≤ U) (hp : 0 < 1+gainBound α U*θ) (z : ℤ) (t : Time) :
    let X := fun s => scoreFromZero N (marks ∘ B) .output u z s
    let m := fun s => ∫ ω, X s ω ∂P
    θ * (m ((1+gainBound α U*θ).toNNReal * t) - m t) ≤ gainBound α U^2 * θ^2 * t := by
  have hd := gainBound_ge α ((abs_nonneg _).trans hu)
  have hb := shifted_mean (m:=readMean P N B u (fun f => f z))
    (fun hx hy => site_duration h ha hu z hx hy) (zero_le_one.trans hd) hp t.coe_nonneg
  simpa only [readMean,scoreProfile,Real.toNNReal_mul' t.coe_nonneg,Real.toNNReal_coe] using hb

omit [IsProbabilityMeasure P] in
lemma centre_exp {X : Ω → ℝ} {m y c : ℝ}
    (hi : Integrable (fun ω => Real.exp (θ * X ω)) P)
    (hb : (∫ ω, Real.exp (θ * X ω) ∂P) ≤ Real.exp (θ * y))
    (hd : θ*(y-m) ≤ c) :
    Integrable (fun ω => Real.exp (θ*(X ω - m))) P ∧
      (∫ ω, Real.exp (θ*(X ω - m)) ∂P) ≤ Real.exp c := by
  simp only [mul_sub,Real.exp_sub]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hb (Real.exp_pos _).le).trans
    (by rw [← Real.exp_sub,← mul_sub]; exact Real.exp_le_exp.mpr hd)

end TetrominoDeposition.Cell
