module

public import TetrominoDeposition.Ordered.FrequencyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  {m : ℕ} {τ : Measure O} {Q : Measure X} {ε η : ℝ}

/-- An all-fail witness of size at least m/200 costs at most ε^m.
Use subsets of the full index set, even when half of the events are empty. -/
lemma one_colour [IsProbabilityMeasure Q] {E : Fin m → Set X} (h : iIndepSet E Q)
    (hε : 0 ≤ ε) (he : ε ≤ 1) (hp : ∀ i, Q.real (E i) ≤ ε^200) :
    Q.real {x | m < 200 * failures E x} ≤ (2*ε)^m := by
  let witness (S : Finset (Fin m)) := if m < 200 * S.card then ⋂ i ∈ S, E i else ∅
  have hw (S : Finset (Fin m)) : Q.real (witness S) ≤ ε^m := by
    dsimp only [witness]
    split
    · rename_i hs
      rw [measureReal_def, h.meas_biInter, ENNReal.toReal_prod]
      apply le_trans _ (pow_le_pow_of_le_one hε he hs.le)
      rw [pow_mul, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => ENNReal.toReal_nonneg) (fun i _ => hp i)
    · simpa only [measureReal_empty] using pow_nonneg hε m
  have hs : {x | m < 200 * failures E x} ⊆ ⋃ S, witness S := by
    intro x hx
    let S := Finset.univ.filter fun i => x ∈ E i
    have hc : m < 200 * S.card := by
      change m < 200 * failures E x at hx
      simpa only [failures, Finset.sum_boole, Nat.cast_id, S] using hx
    refine mem_iUnion.mpr ⟨S, ?_⟩
    rw [show witness S = ⋂ i ∈ S, E i from ite_eq_left hc]
    exact mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp hi).2
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le witness).trans
    ((Finset.sum_le_sum fun i _ => hw i).trans_eq ?_))
  simp [Fintype.card_finset, mul_pow]

def byColour (E : Fin m → Set X) (c : Fin 2) (i : Fin m) :=
  if i.val % 2 = c.val then E i else ∅

omit [MeasurableSpace X] in
lemma split_count (E : Fin m → Set X) (x : X) :
    failures E x = failures (byColour E 0) x + failures (byColour E 1) x := by
  unfold failures
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases h with h | h <;> simp [byColour, h]

lemma LocalTest.tail [IsProbabilityMeasure Q] {E : Fin m → Set X} (h : LocalTest Q ε E)
    (hε : 0 ≤ ε) (he : ε ≤ 1) : Q.real (excess E) ≤ 2 * (2*ε)^m := by
  let bad (c : Fin 2) := {x | m < 200 * failures (byColour E c) x}
  have hp (c : Fin 2) : Q.real (bad c) ≤ (2*ε)^m := by
    apply one_colour (h.2 c) hε he
    intro i
    split
    · exact h.1 _
    · simpa using pow_nonneg hε 200
  have hs : excess E ⊆ bad 0 ∪ bad 1 := by
    intro x hx
    change m < 100 * failures E x at hx
    rw [split_count E x] at hx
    change m < 200 * failures (byColour E 0) x ∨ m < 200 * failures (byColour E 1) x
    omega
  rw [two_mul]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add (hp 0) (hp 1)))

end TetrominoDeposition.Ordered
