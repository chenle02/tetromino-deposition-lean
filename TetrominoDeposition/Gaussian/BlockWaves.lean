/-
Le Chen. Dimensionless fourth moments on a step and on its containing block. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MeanBudget
public import TetrominoDeposition.Gaussian.StepClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

def wave (l : ℕ) (x : ℤ) (X : Profile ℝ) :=
  oscillation l x X / Real.sqrt l

def WaveBound (μ : Law) (C : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ x : ℤ,
    Integrable (fun X => wave l x X ^ 4) μ ∧ (∫ X, wave l x X ^ 4 ∂μ) ≤ C

lemma wave_bound {μ : Law} (hp : ProfileInput μ) :
    ∃ C : ℝ, 0 < C ∧ WaveBound μ C := by
  obtain ⟨_,C,_,hC,h⟩ := hp.2.2.2
  refine ⟨C,hC,fun l hl x => ?_⟩
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  obtain ⟨hi,he⟩ := (h l hl).2 x
  have eq : Real.sqrt l ^ 4 = (l:ℝ)^2 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hl'.le]
  simp only [wave,div_pow,eq]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  exact (div_le_iff₀ (sq_pos_of_pos hl')).mpr he

lemma wave_bounds {k n : ℕ} {x i : ℤ} (hk : 1 ≤ k) (hi : i ∈ radius k)
    (X : Profile ℝ) :
    |(X (x+i) - X x) / Real.sqrt n| ≤
      wave k x X * Real.sqrt ((k:ℝ)/n) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he : |X (x+i) - X x| ≤ oscillation k x X :=
    Finset.le_sup' (fun j => |X (x+j) - X x|) hi
  rw [wave,Real.sqrt_div hk'.le,← mul_div_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hk').ne',
    abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right he (Real.sqrt_nonneg _)

lemma wave_nonneg (k : ℕ) (x : ℤ) (X : Profile ℝ) : 0 ≤ wave k x X := by
  have hi : (0 : ℤ) ∈ radius k := Finset.mem_Icc.mpr (by omega)
  exact div_nonneg ((abs_nonneg _).trans
    (Finset.le_sup' (fun j => |X (x+j) - X x|) hi)) (Real.sqrt_nonneg _)

lemma sqrt_block (m l n : ℕ) :
    Real.sqrt ((↑(m*l : ℕ) : ℝ) / n) = Real.sqrt ((m:ℝ) * (l / (n:ℝ))) := by
  rw [Nat.cast_mul,mul_div_assoc]

end TetrominoDeposition.Gaussian
