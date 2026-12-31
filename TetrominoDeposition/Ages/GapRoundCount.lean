/-
Le Chen. Counting integer changes of centre under a variation budget. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRoundWeight
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {L B c : ℝ} {n : ℕ}

/-- Bound the cardinality by summing product weights on a finite cube. -/
lemma gap_round_card (S : Finset ℤ) (A : Finset (Fin n → ℤ))
    (ha : A ⊆ Fintype.piFinset (fun _ : Fin n => S))
    (hb : ∀ f ∈ A, L * (∑ i, |(f i:ℝ)|) ≤ c/2*n)
    (hw : (∑ j ∈ S, Real.exp (-L * |(j:ℝ)|)) ≤ Real.exp (c/2)) :
    (A.card : ℝ) ≤ Real.exp (c*n) := by
  let g := fun j : ℤ => Real.exp (-L * |(j:ℝ)|)
  have hp (f : Fin n → ℤ) (hf : f ∈ A) :
      Real.exp (-(c/2*n)) ≤ ∏ i, g (f i) := by
    unfold g
    rw [← Real.exp_sum,← Finset.mul_sum,neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (hb _ hf))
  refine (mul_le_mul_iff_left₀ (Real.exp_pos (-(c/2*n)))).mp ?_
  calc
    _ = ∑ _ ∈ A, Real.exp (-(c/2*n)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ f ∈ A, ∏ i, g (f i) := Finset.sum_le_sum hp
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i, g (f i) :=
      Finset.sum_le_sum_of_subset_of_nonneg ha fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    _ = (∑ j ∈ S, g j)^n := (Finset.sum_pow' S g n).symm
    _ ≤ Real.exp (c/2)^n :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hw n
    _ = _ := by rw [← Real.exp_natCast_mul,← Real.exp_add]; congr 1; ring

lemma gap_round_count (hL : 0 < L) (n : ℕ) (hB : L * B ≤ c/2*n)
    (hw : ∀ S : Finset ℤ, (∑ j ∈ S, Real.exp (-L * |(j:ℝ)|)) ≤ Real.exp (c/2)) :
    ∃ A : Finset (Fin n → ℤ), (A.card : ℝ) ≤ Real.exp (c*n) ∧
      ∀ f : Fin n → ℤ, (∑ i, |(f i:ℝ)|) ≤ B → f ∈ A := by
  classical
  let S := Finset.Icc ⌈-B⌉ ⌊B⌋
  let A := (Fintype.piFinset (fun _ : Fin n => S)).filter
    (fun f => (∑ i, |(f i:ℝ)|) ≤ B)
  refine ⟨A,gap_round_card S A (Finset.filter_subset _ _) ?_ (hw S),?_⟩
  · intro f hf
    exact (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hf).2 hL.le).trans hB
  intro f hf
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,hf⟩
  have h : |(f i:ℝ)| ≤ B :=
    (Finset.single_le_sum (f := fun i => |(f i:ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hf
  unfold S
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
  exact abs_le.mp h

end TetrominoDeposition.Ages.Diagram
