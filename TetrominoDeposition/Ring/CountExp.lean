/-
Le Chen. Exponential moment from a fixed-count depth bound. Book, Chapter 6.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ring

/-- The summand at the realized depth gives the whole exponential.
The remaining summands are nonnegative. -/
lemma count_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℕ} (mD : Measurable D) {m : ℕ} (hD : ∀ ω, D ω ≤ m)
    {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ k : ℕ, P.real {ω | k ≤ D ω} ≤ (m.choose k : ℝ) * a^k) :
    Integrable (fun ω => Real.exp (D ω)) P ∧
      (∫ ω, Real.exp (D ω) ∂P) ≤ Real.exp (Real.exp 1 * a * (m : ℝ)) := by
  let A := fun k : ℕ => {ω | k ≤ D ω}
  let Y := fun k : ℕ => (A k).indicator (fun _ => Real.exp k)
  have hm (k : ℕ) : MeasurableSet (A k) :=
    mD (Set.to_countable {n : ℕ | k ≤ n}).measurableSet
  have hi (k : ℕ) : Integrable (Y k) P :=
    (integrable_const (Real.exp k)).indicator (hm k)
  have hs : Integrable (fun ω => ∑ k ∈ Finset.range (m+1), Y k ω) P :=
    integrable_finsetSum _ (fun k _ => hi k)
  have hb (ω : Ω) : Real.exp (D ω) ≤ ∑ k ∈ Finset.range (m+1), Y k ω := by
    have he : Y (D ω) ω = Real.exp (D ω) :=
      indicator_of_mem (show ω ∈ A (D ω) from le_refl (D ω)) _
    refine he.symm.le.trans (Finset.single_le_sum (f := fun k => Y k ω) ?_
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hD ω))))
    exact fun _ _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hx : Integrable (fun ω => Real.exp (D ω)) P := by
    refine hs.mono' ((measurable_of_countable (fun n : ℕ => Real.exp n)).comp
      mD).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb ω
  refine ⟨hx, (integral_mono hx hs hb).trans ?_⟩
  calc
    _ ≤ (Real.exp 1 * a + 1) ^ m := by
      rw [integral_finsetSum _ (fun k _ => hi k), add_pow]
      refine Finset.sum_le_sum fun k _ => ?_
      unfold Y
      rw [integral_indicator_const _ (hm k), smul_eq_mul, one_pow, mul_one, mul_pow]
      refine (mul_le_mul_of_nonneg_right (ht k) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_natCast_mul, mul_one]
      ac_rfl
    _ ≤ Real.exp (Real.exp 1 * a) ^ m :=
      pow_le_pow_left₀ (add_nonneg (mul_nonneg (Real.exp_pos _).le ha) zero_le_one)
        (Real.add_one_le_exp _) m
    _ = _ := by rw [← Real.exp_natCast_mul, mul_comm (m : ℝ)]

end TetrominoDeposition.Ring
