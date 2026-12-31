/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.JoinRadius

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

def boxSum (z : ℤ) (θ m : ℝ) (i : ℕ) (f : Profile ℝ) :=
  ∑ j ∈ joinSites z i, Real.exp (θ * (f j - m))

lemma boxSum_meas (z : ℤ) (θ m : ℝ) (i : ℕ) : Measurable (boxSum z θ m i) := by
  unfold boxSum
  fun_prop

lemma boxSum_nonneg (z : ℤ) (θ m : ℝ) (i : ℕ) (f : Profile ℝ) :
    0 ≤ boxSum z θ m i f :=
  Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)

lemma boxSum_bound {f : Profile ℝ} {x m : ℝ} {i : ℕ}
    (he : ∃ j ∈ joinSites z i, x ≤ f j) (hθ : 0 ≤ θ) :
    Real.exp (θ * (x-m)) ≤ boxSum z θ m i f := by
  obtain ⟨j,hj,hh⟩ := he
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith : x-m ≤ f j-m) hθ)).trans
    (Finset.single_le_sum (f:=fun l => Real.exp (θ * (f l - m)))
      (fun _ _ => (Real.exp_pos _).le) hj)

omit [IsProbabilityMeasure P] in
lemma boxSum_mean {F : Ω → Profile ℝ} {m c : ℝ}
    (hi : ∀ j, Integrable (fun ω => Real.exp (θ * (F ω j - m))) P)
    (hb : ∀ j, (∫ ω, Real.exp (θ * (F ω j - m)) ∂P) ≤ c) (z : ℤ) (i : ℕ) :
    Integrable (boxSum z θ m i ∘ F) P ∧
      (∫ ω, boxSum z θ m i (F ω) ∂P) ≤ (2*(i:ℝ)+1)*c := by
  refine ⟨integrable_finsetSum (joinSites z i) (fun j _ => hi j),?_⟩
  unfold boxSum
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact (Finset.sum_le_sum (s:=joinSites z i) fun j _ => hb j).trans
    (le_of_eq (by rw [Finset.sum_const,nsmul_eq_mul,joinSites_card]; push_cast; rfl))

end TetrominoDeposition.Cell
