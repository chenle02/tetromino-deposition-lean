/-
Le Chen. Counting ordered choices in a Poisson number of launches. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- Removing k chosen launches leaves a normalized Poisson series.
The calculation also applies at zero time and when k is zero. -/
lemma poisson_choose_sum (t : Time) (k : ℕ) :
    HasSum (fun n : ℕ => (poissonMeasure t).real {n} * (n.choose k : ℝ))
      ((t : ℝ)^k / k.factorial) := by
  have hz : ∑ n ∈ Finset.range k, (poissonMeasure t).real {n} * (n.choose k : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn),Nat.cast_zero,mul_zero]
  rw [← hasSum_nat_add_iff' k,hz,sub_zero]
  have hs := (hasSum_one_poissonMeasure t).mul_right ((t : ℝ)^k / k.factorial)
  rw [one_mul] at hs
  refine hs.congr_fun fun n => ?_
  have hf : ((n+k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n+k).factorial_ne_zero
  rw [poissonMeasure_real_singleton,pow_add,Nat.cast_choose ℝ (Nat.le_add_left k n),
    Nat.add_sub_cancel_right,← mul_div_assoc,div_mul_cancel₀ _ hf,div_mul_div_comm,
    mul_assoc,mul_comm (k.factorial : ℝ) (n.factorial : ℝ)]

/-- Average the fixed-count union bound over the total rate L clock.
Each of k selected ranks has 24 offset pairs and a prescribed uniform anchor. -/
lemma poisson_search_sum (L : ℕ) (hL : 0 < L) (d : Time) (k : ℕ) :
    HasSum (fun n : ℕ => (poissonMeasure (L*d)).real {n} *
      ((n.choose k : ℝ) * (24 / (L : ℝ))^k)) ((24 * (d : ℝ))^k / k.factorial) := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have he : ((L : ℝ) * (d : ℝ)) * (24 / L) = 24 * (d : ℝ) := by
    rw [mul_comm (L : ℝ),mul_assoc,mul_div_cancel₀ _ hL',mul_comm]
  have hs := (poisson_choose_sum (L*d) k).mul_right ((24 / (L : ℝ))^k)
  rw [NNReal.coe_mul,NNReal.coe_natCast,div_mul_eq_mul_div,← mul_pow,he] at hs
  simpa only [mul_assoc] using hs

end TetrominoDeposition.Ring
