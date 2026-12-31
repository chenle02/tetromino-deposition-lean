/-
Le Chen. A light fractional cover or a packing with bounded total cost. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.FlowFractional
public import TetrominoDeposition.Shells.Interior.PackTotal

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

lemma Pack.full_cost {p : History} {X : AxisZ} {a b : Layer}
    (hc : Cutting X) (hp : p.Across X none a b) (v : ℝ) :
    (p.restrict a b).cost v = p.cost v := by
  obtain ⟨hp,rfl,rfl⟩ := hp
  have h := Diameter.splice_cost hc hp hp.1 hp.2.1 ⟨le_rfl,hp.2.2.1,le_rfl⟩ v
  rw [Diameter.splice_cost_zero hc hp ⟨hp.1,le_rfl,hp.2.2.1⟩,
    Diameter.splice_cost_zero hc hp ⟨hp.2.1,hp.2.2.1,le_rfl⟩,zero_add,add_zero] at h
  exact h.symm

/-- On a regular record satisfying the S0 cutting laws, either the box
admits a light cover or it contains disjoint crossings whose total cost
is at most the sum of the individual budgets. -/
theorem bandFlow : BandFlow := by
  intro X hx hc a b _ J hJ v d k hk
  rcases flow_fractional hx hJ a b v d hk with h | ⟨ι,I,p,m,hp,hm,ht,hcap⟩
  · exact .inl h
  right
  have hs : Pack.Strip X J p (before a) (after b) := by
    refine ⟨fun i => (hp i).1.1.1,fun i => (hp i).2,.inl rfl,.inr (.inl rfl),?_⟩
    intro i
    obtain ⟨hi,ha,hb⟩ := (hp i).1.1
    rw [← ha,← hb]
    exact ⟨le_rfl,hi.2.2.1,le_rfl⟩
  refine (hs.round hx hc hm v).packed ht hcap ?_
  calc
    _ ≤ ∑ i, m i * d := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pack.full_cost hc (hp i).1.1]
      exact mul_le_mul_of_nonneg_left (hp i).1.2 (hm i)
    _ = _ := by rw [← Finset.sum_mul,ht]

end TetrominoDeposition.Shells.Interior
