/-
Le Chen. Counting marked lists with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripLists

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {n j K L : ℕ} {M : Fin n → ℤ → Set Ω} {p : ℝ}

/-- The index set of the union is deterministic. -/
lemma union_bound (hf : (stripLists n j K L).Finite)
    (hm : ∀ i k, k ∈ shifts K → NullMeasurableSet (M i k) P)
    (hb : ∀ q ∈ stripLists n j K L, P.real (⋂ i, M (q.1 i) (q.2 i)) ≤ p^(j+1)) :
    NullMeasurableSet (markedList M j K L) P ∧
    P.real (markedList M j K L) ≤ ((stripLists n j K L).ncard:ℝ) * p^(j+1) := by
  let E := fun q : Entry n j => ⋂ i, M (q.1 i) (q.2 i)
  have he : markedList M j K L = ⋃ q ∈ hf.toFinset, E q := by
    ext ω
    simp only [markedList,mem_ofPred_eq,exists_prop,mem_iUnion,hf.mem_toFinset,E,mem_iInter]
  rw [he]
  constructor
  · refine NullMeasurableSet.biUnion hf.toFinset.countable_toSet ?_
    intro q hq
    exact NullMeasurableSet.iInter fun i => hm _ _ ((hf.mem_toFinset.mp hq).2.1 i)
  · refine (measureReal_biUnion_finset_le _ E).trans ?_
    calc
      _ ≤ ∑ _q ∈ hf.toFinset, p^(j+1) :=
        Finset.sum_le_sum fun q hq => hb q (hf.mem_toFinset.mp hq)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,← ncard_coe_finset,hf.coe_toFinset]

end StripLists

end TetrominoDeposition.Cell
