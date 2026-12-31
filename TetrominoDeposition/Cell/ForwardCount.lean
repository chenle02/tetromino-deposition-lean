/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.ForwardGrid
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

/-- The same bin argument as Graphical.ordered_joint, with every previous
hit strictly before the available bins. Repeated anchors are permitted. -/
lemma forward_joint (h : Clocks P N) (s r : Time) (J C : Finset ℤ)
    (M k : ℕ) (x : ℤ) (m : ℕ) (hm : m ≤ M) (F : Finset (ℤ × ℕ))
    (hf : ∀ p ∈ F, p.2 < M-m) :
    P.real (allHit N s r F ∩ forwardGrid N s r J C M k x m) ≤
      P.real (allHit N s r F) * m.choose k * (J.card * C.card * (r : ℝ))^k := by
  induction k generalizing x m F with
  | zero => simp [forwardGrid]
  | succ k ih =>
    let L : ℝ := J.card * C.card * (r : ℝ)
    let B (i : ℕ) := P.real (allHit N s r F) * r * (i.choose k : ℝ) * L^k
    rw [forwardGrid]
    refine le_trans (bound_union (Finset.range m) _ _ (fun i => C.card * (J.card * B i)) ?_) ?_
    · intro i hi
      have him := Finset.mem_range.mp hi
      refine bound_union_const C _ _ _ fun c _ => ?_
      refine bound_union_const J _ _ _ fun j _ => ?_
      let p := (x-c,M-(i+1))
      have hp : p ∉ F := by
        intro hmem
        have hlt := hf p hmem
        dsimp [p] at hlt
        omega
      have hb : ∀ q ∈ insert p F, q.2 < M-i := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · dsimp [p]
          omega
        · have := hf q hq
          omega
      have he : allHit N s r F ∩ occupied N s r p = allHit N s r (insert p F) := by
        rw [inter_comm, allHit, allHit, Finset.set_biInter_insert]
      rw [← Set.inter_assoc, he]
      exact (ih (x-c+j) i (him.le.trans hm) (insert p F) hb).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hit_insert h s r hp) (Nat.cast_nonneg _))
          (by positivity))
    · unfold B L
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_choose, pow_succ]
      exact le_of_eq (by ring)

lemma forward_bound [IsProbabilityMeasure P] (h : Clocks P N) (s r : Time)
    (J C : Finset ℤ) (k : ℕ) (x : ℤ) (m : ℕ) :
    P.real (forwardGrid N s r J C m k x m) ≤
      (J.card * C.card * (m * (r : ℝ)))^k / k.factorial := by
  have hb := forward_joint h s r J C m k x m le_rfl ∅ (by simp)
  simp only [allHit, Finset.notMem_empty, iInter_of_empty, iInter_const, univ_inter,
    probReal_univ, one_mul] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k m)
    (by positivity)).trans ?_)
  apply le_of_eq
  rw [div_mul_eq_mul_div, ← mul_pow]
  congr 2
  ring

end TetrominoDeposition.Cell
