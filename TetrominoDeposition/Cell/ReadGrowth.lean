/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.ReadInitial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

def siteMoment (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (u c T : ℝ) :=
  ∫ ω, Real.exp (c * scoreProfile N B u T ω 0) ∂P

lemma control_mean (h : MarkedClocks α P N B) (A : Finset ℤ) (u T C c : ℝ) :
    (∫ ω, readControl N B A u T C c ω ∂P) = A.card * siteMoment P N B u c T * C := by
  have he (i : ℤ) : (∫ ω, Real.exp (c * scoreProfile N B u T ω i) ∂P) =
      siteMoment P N B u c T :=
    ((same_score (cell_inputs h) .output u T.toNNReal i).comp
      (show Measurable (fun x : ℝ => Real.exp (c*x)) by fun_prop)).integral_eq
  have hi (i : ℤ) (_ : i ∈ A) : Integrable (fun ω =>
      C * Real.exp (c * scoreProfile N B u T ω i)) P :=
    (score_exp_int (cell_inputs h) .output u i T.toNNReal c).const_mul C
  unfold readControl
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul,he,Finset.sum_const,nsmul_eq_mul]
  ring

lemma error_upper (h : MarkedClocks α P N B) (hf : LocalRead A F)
    {T : ℝ} (ht : t ≤ T) (u θ a : ℝ) :
    readError P N B u θ a F t ≤ A.card * siteMoment P N B u |θ| T *
      Real.exp (readLevel θ F) := by
  unfold readError
  rw [← control_mean h]
  refine (sub_le_self _ (Real.exp_pos _).le).trans
    (integral_mono_ae ((hf.test_exp θ).integrable h u t) (control_int h _ _ _ _ _) ?_)
  filter_upwards [profile_nonneg h,profile_increases h] with ω hn hm
  obtain ⟨i,hi,hb⟩ := hf.height _ (hn u t)
  refine le_trans ?_ (control_le A (Real.exp_pos _).le (abs_nonneg θ) (hm u ht) hi)
  simp only [expRead,← Real.exp_add,readLevel,Real.exp_le_exp,← mul_add]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

end TetrominoDeposition.Cell
