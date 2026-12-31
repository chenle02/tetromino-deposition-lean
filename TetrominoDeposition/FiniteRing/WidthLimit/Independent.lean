/-
Le Chen. T:width-limit, the mean square error of a separated sample. Book, Chapter 6.
-/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Average
public import TetrominoDeposition.Ring.ComparisonClosure
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

lemma independent_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type} [Fintype ι] [Nonempty ι] (X : ι → Ω → ℝ)
    {Y : Ω → ℝ} (hy : MemLp Y 2 P) (hd : ∀ i, IdentDistrib (X i) Y P P)
    (hi : ∀ i j, i ≠ j → IndepFun (X i) (X j) P) (c : ℝ) :
    mse P (fun ω => sample (fun i => X i ω)) c =
      variance Y P / (Fintype.card ι : ℝ) + ((∫ ω, Y ω ∂P) - c)^2 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx (i : ι) : MemLp (X i) 2 P := (hd i).memLp_iff.mpr hy
  have hm : (∫ ω, sample (fun i => X i ω) ∂P) = ∫ ω, Y ω ∂P := by
    unfold sample
    rw [integral_div, integral_finsetSum (f := X) _ fun i _ => (hx i).integrable one_le_two]
    simp only [fun i => (hd i).integral_eq, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
  have hv : variance (∑ i, X i) P = (Fintype.card ι : ℝ) * variance Y P := by
    rw [IndepFun.variance_sum (fun i _ => hx i) (fun i _ j _ hij => hi i j hij)]
    simp only [fun i => (hd i).variance_eq, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have he : (fun ω => sample (fun i => X i ω)) =
      fun ω => (∑ i, X i) ω * (Fintype.card ι : ℝ)⁻¹ := by
    funext ω
    simp only [sample, Finset.sum_apply, div_eq_mul_inv]
  unfold mse
  rw [square_center (sample_mem X hx) c, hm, he, variance_mul_const, hv]
  congr 1
  field_simp

end TetrominoDeposition.FiniteRing.Limit
