/-
Le Chen. Apply finite duality to all cheap crossings in the box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.FlowDual
public import TetrominoDeposition.Shells.Interior.FlowVertex

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

lemma flow_fractional {X : AxisZ} (h : RegularAxis X) {J : Set ℤ} (hJ : J.Finite)
    (a b v d : ℝ) {k : ℕ} (hk : 0 < k) :
    Light a b v d J X k ∨
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → History) (m : ι → ℝ),
      (∀ j, BoxCrossing v a b d J X (p j)) ∧ (∀ j, 0 ≤ m j) ∧
      (∑ j, m j) = k ∧ ∀ c i, Vertex a b J X c i →
        (∑ j, if (p j).site c = i then m j else 0) ≤ 1 := by
  classical
  let V := vertices a b J X
  let : Fintype V := (vertices_finite h hJ a b).fintype
  let P := {p | BoxCrossing v a b d J X p}
  let x := fun (p : P) (i : V) => p.1.site i.1.1 = i.1.2
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rcases flow_dual x k hk' with ⟨w,hw,ht,hs⟩ | ⟨ι,I,p,m,hm,ht,hcap⟩
  · left
    let e := (Fintype.equivFin V).symm
    refine ⟨Fintype.card V,fun j => (e j).1.1,fun j => (e j).1.2,
      fun j => w (e j),fun j => ⟨(e j).2,hw (e j)⟩,?_,?_⟩
    · exact (Fintype.sum_equiv e _ w fun _ => rfl).trans_lt ht
    · intro p hp
      refine (hs ⟨p,hp⟩).trans_eq ?_
      exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · right
    exact ⟨ι,I,fun j => (p j).1,m,fun j => (p j).2,hm,ht,fun c i hci => hcap ⟨(c,i),hci⟩⟩

end TetrominoDeposition.Shells.Interior
