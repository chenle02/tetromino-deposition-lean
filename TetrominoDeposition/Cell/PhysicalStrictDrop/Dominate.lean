/-
Le Chen. Each path contributes at most the sum over deterministic records. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Charge
public import TetrominoDeposition.Cell.CutRoute

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

lemma exp_step {θ l ζ X c A : ℝ} {i : ℤ} (ht : 0 < θ)
    (h : X ≤ c - l*ζ/3*|(i:ℝ)| + A) :
    ENNReal.ofReal (Real.exp (θ*X)) ≤
      ENNReal.ofReal (Real.exp (θ*c)) * (penalty θ l ζ i * ENNReal.ofReal (Real.exp (θ*A))) := by
  unfold penalty
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left h ht.le]))

variable {n : Counts} {a : Marks} {G : Reader} {t : Time}
  {v b ζ p l θ : ℝ}

lemma path_bound (hn : good n) (hg : Reads G t v b ζ p l)
    (hb : 0 < b) (hz : 0 < ζ) (hl : 0 < l) (ht : 0 < θ)
    {j : ℕ} {x y q : ℤ} {z : ℝ} (hw : q ∈ weightsAt n a 0 (j*t) x y)
    (hy : |(y:ℝ) - z| ≤ ζ*b^2) :
    ENNReal.ofReal (Real.exp (θ * (pathScore t v b p j x y q - l * offset b y z))) ≤
      partition G t b θ l ζ (n,a) j z := by
  induction j generalizing y q z with
  | zero =>
    obtain ⟨cs,hr⟩ := hw
    rw [Nat.cast_zero,zero_mul] at hr
    cases hr with
    | stop =>
      simp only [pathScore,Nat.cast_zero,zero_mul,NNReal.coe_zero,Int.cast_zero,
        sub_self,mul_zero,zero_add,zero_div,zero_sub,partition]
      have h : 0 ≤ offset b x z := by unfold offset; positivity
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos ht.le (neg_nonpos.mpr (mul_nonneg hl.le h))))).trans_eq
          ENNReal.ofReal_one
    | step hu => exact (not_lt_of_ge hu.2 hu.1).elim
  | succ j ih =>
    obtain ⟨cs,hr⟩ := hw
    rw [Nat.cast_succ,add_mul,one_mul] at hr
    obtain ⟨k,late,early,u,r,hr',hu,_,rfl⟩ :=
      cut_route (show (0:Time) ≤ j*t from bot_le) le_self_add hr
    obtain ⟨i,hi,he⟩ := charge_step hn hg hb hz hl (w := j*t) (k := k) (r := r)
      ⟨late,hr'⟩ hy
    have h := ih (q := u) ⟨early,hu⟩ hi
    rw [score_split t v b p j x k,partition]
    refine (exp_step (i := i) (l := l) (ζ := ζ) ht ?_).trans
      (mul_le_mul_right (le_trans (mul_le_mul_right h _) (le_tsum (fun u : ℤ =>
        penalty θ l ζ u * partition G t b θ l ζ (n,a) j (z + (1+ζ*u)*b^2)) i)) _)
    linarith only [he]

end TetrominoDeposition.Cell.PhysicalStrictDrop
