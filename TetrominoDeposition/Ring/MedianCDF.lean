/-
Le Chen. At an integer Poisson mean, the cumulative mass is at least half. Book, Chapter 6.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

def poissonTerm (k : ℕ) (x : ℝ) := Real.exp (-x) * x^k / k.factorial

def poissonCDF (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range (n+1), poissonTerm k x

private lemma poissonTerm_succ_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (poissonTerm (k+1)) (poissonTerm k x - poissonTerm (k+1) x) x := by
  have hd := ((hasDerivAt_id' x).neg.exp.mul (hasDerivAt_pow (k+1) x)).div_const
    ((k+1).factorial : ℝ)
  refine hd.congr_deriv ?_
  unfold poissonTerm
  simp only [Pi.neg_apply]
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hk : ((k+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp
  ring

private lemma poissonCDF_succ (n : ℕ) :
    poissonCDF (n+1) = poissonCDF n + poissonTerm (n+1) := by
  funext x
  exact Finset.sum_range_succ (fun k => poissonTerm k x) (n+1)

lemma poissonCDF_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poissonCDF n) (-poissonTerm n x) x := by
  induction n with
  | zero =>
    have he : poissonCDF 0 = (fun y => Real.exp (-y)) := by
      funext y
      simp [poissonCDF,poissonTerm]
    rw [he]
    simpa [poissonTerm] using (hasDerivAt_id' x).neg.exp
  | succ n ih =>
    rw [poissonCDF_succ]
    exact (ih.add (poissonTerm_succ_deriv n x)).congr_deriv (by ring)

lemma poissonCDF_zero (n : ℕ) : poissonCDF n 0 = 1 := by
  rw [poissonCDF, Finset.sum_range_succ']
  simp [poissonTerm]

/-- The exponential estimate at 2y/n compares the two masses directly. -/
private lemma poissonTerm_reflect {n : ℕ} {y : ℝ} (hy : 0 < y) (hyn : y < n) :
    poissonTerm n (n-y) ≤ poissonTerm n (n+y) := by
  have hn : (0 : ℝ) < n := hy.trans hyn
  let r : ℝ := 2*y/n
  have hr : r < 2 := (div_lt_iff₀ hn).mpr (by linarith)
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg zero_le_two hy.le) hn.le
  have he : Real.exp r * ((n : ℝ)-y) ≤ n+y := by
    apply (le_div_iff₀ (sub_pos.mpr hyn)).mp
    refine (Real.exp_le_two_add_div_two_sub hr0 hr).trans_eq ?_
    apply (div_eq_div_iff (sub_pos.mpr hr).ne' (sub_pos.mpr hyn).ne').mpr
    unfold r
    field_simp
  have hp := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos r).le (sub_pos.mpr hyn).le) he n
  have hnr : (n : ℝ) * r = 2*y := mul_div_cancel₀ _ hn.ne'
  rw [mul_pow, ← Real.exp_natCast_mul, hnr] at hp
  have hi := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-(n+y))).le
  rw [← mul_assoc, ← Real.exp_add, show -((n : ℝ)+y) + 2*y = -(n-y) by ring] at hi
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg n.factorial)

/-- The sum of the two reflected cumulative probabilities decreases
from 2F(n) to F(2n) + F(0). The latter is at least one. -/
lemma half_le_poissonCDF (n : ℕ) : 1/2 ≤ poissonCDF n n := by
  let G (y : ℝ) := poissonCDF n (n+y) + poissonCDF n (n-y)
  let d (y : ℝ) := poissonTerm n (n-y) - poissonTerm n (n+y)
  have hd (y : ℝ) : HasDerivAt G (d y) y := by
    have hp := (poissonCDF_deriv n (n+y)).comp y ((hasDerivAt_id' y).const_add (n : ℝ))
    have hm := (poissonCDF_deriv n (n-y)).comp y ((hasDerivAt_id' y).const_sub (n : ℝ))
    refine (hp.add hm).congr_deriv ?_
    unfold d
    ring
  have hm : AntitoneOn G (Icc 0 (n : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    exact sub_nonpos.mpr (poissonTerm_reflect hy.1 hy.2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hh := hm (left_mem_Icc.mpr hn) (right_mem_Icc.mpr hn) hn
  simp only [G,sub_self,poissonCDF_zero,add_zero,sub_zero] at hh
  have h0 : 0 ≤ poissonCDF n ((n : ℝ)+n) := by
    unfold poissonCDF
    refine Finset.sum_nonneg fun k _ => ?_
    unfold poissonTerm
    positivity
  linarith only [hh,h0]

end TetrominoDeposition.Ring
