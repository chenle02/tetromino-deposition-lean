/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.RadiusMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Sum over the possible values of an independent random index. The
discrete family need not have identical distributions or independent entries. -/
lemma random_index_sum {X : Ω → ℝ} {R : Ω → ℕ} {Y : ℕ → Ω → ℝ} {C : ℕ → ℝ}
    (hx : Integrable X P) (hn : ∀ ω, 0 ≤ X ω)
    (mr : Measurable R) (hi : ∀ i, IndepFun R (Y i) P)
    (hy : ∀ i, Integrable (Y i) P) (hp : ∀ i ω, 0 ≤ Y i ω)
    (hc : Integrable (C ∘ R) P) (hcn : ∀ i, 0 ≤ C i)
    (hb : ∀ i, (∫ ω, Y i ω ∂P) ≤ C i)
    (he : ∀ᵐ ω ∂P, X ω ≤ Y (R ω) ω) :
    (∫ ω, X ω ∂P) ≤ ∫ ω, C (R ω) ∂P := by
  let test (i : ℤ) (j : ℕ) : ℝ := if i = (j:ℤ) then 1 else 0
  let F i := test i ∘ R
  have hf (i) : Integrable (F i) P := by
    refine (integrable_const (1:ℝ)).mono'
      ((measurable_of_countable (test i)).comp mr).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [F,comp_apply,test]
    split <;> simp
  have hf0 (i) (ω) : 0 ≤ F i ω := by simp [F,test]; split <;> simp
  have ind i := (hi (Int.toNat i)).comp (measurable_of_countable (test i)) measurable_id
  refine integral_cover hx hn (Y:=fun i ω => F i ω * Y i.toNat ω)
    (fun i => (ind i).integrable_mul (hf i) (hy _))
    (fun i ω => mul_nonneg (hf0 i ω) (hp _ _)) ?_ ?_
  · filter_upwards [he] with ω h
    exact ⟨(R ω:ℤ),by simpa [F,test] using h⟩
  intro s
  calc
    _ ≤ ∑ i ∈ s, ∫ ω, F i ω * C i.toNat ∂P := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_mul_const]
      have h : IndepFun (F i) (Y i.toNat) P := ind i
      rw [h.integral_fun_mul_eq_mul_integral (hf i).aestronglyMeasurable
        (hy _).aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (hb _) (integral_nonneg (hf0 i))
    _ ≤ _ := by
      have hj (i : ℤ) (_ : i ∈ s) := (hf i).mul_const (C i.toNat)
      rw [← integral_finsetSum _ hj]
      refine integral_mono (integrable_finsetSum _ hj) hc fun ω => ?_
      simp only [F,comp_apply,test,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Int.toNat_natCast]
      split
      · exact le_rfl
      · exact hcn _

end TetrominoDeposition.Cell
