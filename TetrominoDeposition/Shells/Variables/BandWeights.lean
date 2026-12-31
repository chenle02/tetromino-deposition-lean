/-
Le Chen. The number of shells at each dyadic distance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Frequency
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

/-- Difference of two dyadic exponents, without a choice of orientation. -/
def gap (k j : ℕ) := k - j + (j - k)

def decay (I : Band) (j : ℕ) := Real.exp (-(gap (level I) j : ℝ))

private def code (j : ℕ) (I : Band) : Bool × Bool × Bool :=
  (I.1, decide (I.2 = 0), decide (level I ≤ j))

lemma gap_fiber (F : Finset Band) (j k : ℕ) :
    (F.filter (fun I => gap (level I) j = k)).card ≤ 8 := by
  let T : Finset (Bool × Bool × Bool) := Finset.univ
  have ht : T.card = 8 := by simp [T]
  unfold gap level
  refine le_trans (Finset.card_le_card_of_injOn (t := T) (code j)
    (fun _ _ => Finset.mem_univ _) ?_) ht.le
  rintro ⟨s,a⟩ ha ⟨t,b⟩ hb he
  simp [code,level] at he
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  exact Prod.ext he.1 (by dsimp; omega)

lemma sum_decay_range (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.exp (-(k:ℝ))) + 2 * Real.exp (-(n:ℝ)) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, neg_add, Real.exp_add]
    have h : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(n:ℝ))).le]

/-- Uniform in the finite set. Both unit shells on each side are included. -/
lemma sum_decay (F : Finset Band) (j : ℕ) :
    ∑ I ∈ F, decay I j ≤ 16 := by
  let g := fun I : Band => gap (level I) j
  let n := F.sup g + 1
  have h : ∀ I ∈ F, g I ∈ Finset.range n := fun _ hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  rw [← Finset.sum_fiberwise_of_maps_to h (fun I => decay I j)]
  calc
    _ ≤ ∑ k ∈ Finset.range n, 8 * Real.exp (-(k:ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      let E := F.filter (fun I => g I = k)
      have he : (E.card : ℝ) ≤ 8 := by exact_mod_cast gap_fiber F j k
      calc
        _ = ∑ _I ∈ E, Real.exp (-(k:ℝ)) := by
          apply Finset.sum_congr rfl
          intro I hi
          exact congrArg (fun l : ℕ => Real.exp (-(l:ℝ))) (Finset.mem_filter.mp hi).2
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith [sum_decay_range n, Real.exp_pos (-(n:ℝ))]

end TetrominoDeposition.Shells.Variables
