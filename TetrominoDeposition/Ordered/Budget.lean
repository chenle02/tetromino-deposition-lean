module

public import TetrominoDeposition.Ordered.CutTail
public import TetrominoDeposition.Ordered.Slots

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  {m : ℕ} {τ : Measure O} {Q : Measure X} {ε η : ℝ}

/-- Count the union of the five reasons a retained slot can fail. -/
lemma FrequencyLaws.count {T : Tests (O × X) m} (h : FrequencyLaws τ Q T ε η)
    {x : O × X} (hx : x ∈ T.V) (hd : x ∉ T.discard) :
    100 * (∑ i, if T.ok i x then 0 else 1 : ℕ) ≤ 7*m := by
  have h1 : 100 * failures T.shell x ≤ m := le_of_not_gt (fun hn => hd (Or.inl (Or.inl hn)))
  have h2 : 100 * failures T.extra x ≤ m := le_of_not_gt (fun hn => hd (Or.inl (Or.inr hn)))
  have h3 : 100 * failures T.guard x ≤ m := le_of_not_gt (fun hn => hd (Or.inr hn))
  have h4 := h.left x hx
  have h5 := h.right x hx
  have hi : (∑ i, if T.ok i x then 0 else 1 : ℕ) ≤ failures T.shell x + failures T.extra x +
      failures T.guard x + failures T.left x + failures T.right x := by
    simp only [failures, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h1 : x ∈ T.shell i
    · rw [ite_eq_left h1]; split <;> omega
    by_cases h2 : x ∈ T.extra i
    · rw [ite_eq_left h2]; split <;> omega
    by_cases h3 : x ∈ T.guard i
    · rw [ite_eq_left h3]; split <;> omega
    by_cases h4 : x ∈ T.left i
    · rw [ite_eq_left h4]; split <;> omega
    by_cases h5 : x ∈ T.right i
    · rw [ite_eq_left h5]; split <;> omega
    exact (ite_eq_left (show T.ok i x from ⟨h1, h2, h3, h4, h5⟩)).trans_le (Nat.zero_le _)
  omega

lemma FrequencyLaws.budget {T : Tests (O × X) m} (h : FrequencyLaws τ Q T ε η)
    {x : O × X} (hx : x ∈ T.V) (hd : x ∉ T.discard) {J b : ℕ}
    (hb : 7 * 4 * m ≤ 100 * (J*b)) {idx : Fin J → Fin b → Fin m} (hi : Injective (uncurry idx))
    (ready : Fin J → Fin b → Prop) (hready : ∀ j k, T.ok (idx j k) x → ready j k) :
    4 * (∑ j, ∑ k, if ready j k then (0 : ℝ) else 1) ≤ (J : ℝ) * b := by
  have hv : (∑ j, ∑ k, if ready j k then 0 else 1 : ℕ) ≤
      ∑ i, if T.ok i x then 0 else 1 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_le_sum_of_injOn (uncurry idx) hi.injOn (Finset.subset_univ _) ?_
      (fun _ _ _ => Nat.zero_le _)
    rintro ⟨j,k⟩ _
    change (if ready j k then 0 else 1) ≤ (if T.ok (idx j k) x then 0 else 1)
    split
    · exact Nat.zero_le _
    · rename_i hn
      rw [ite_eq_right (mt (hready j k) hn)]
  have hv' : 4 * (∑ j, ∑ k, if ready j k then 0 else 1 : ℕ) ≤ J*b := by
    have := h.count hx hd
    omega
  exact_mod_cast hv'

end TetrominoDeposition.Ordered
