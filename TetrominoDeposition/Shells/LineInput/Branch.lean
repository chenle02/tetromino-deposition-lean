/-
Le Chen. The finite branching recursion and the full histories it counts. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Peel

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}

/-- Finite branching at a fixed site. The continuation depends on both
the post-layer and the move of the action taken there. -/
lemma finite_node (hX : RegularAxis X)
    (ih : ∀ d ∈ candidates X o a b i, (paths X o d.post b (i+d.move)).Finite) :
    (paths X o a b i).Finite := by
  have h : (⋃ d ∈ candidates X o a b i, List.cons d '' paths X o d.post b (i+d.move)).Finite :=
    (finite_candidates hX o a b i).biUnion fun d hd => (ih d hd).image (List.cons d)
  apply (h.insert []).subset
  rintro (_ | ⟨d,ds⟩) hp
  · exact .inl rfl
  · exact .inr (mem_iUnion₂.mpr ⟨d,head_mem hp,ds,tail_mem hp,rfl⟩)

lemma histories_finite (hp : (paths X o a b i).Finite) :
    {p : History | p.Across X o a b ∧ p.start = i}.Finite := by
  refine (hp.image (History.mk a b i)).subset ?_
  rintro ⟨x,y,j,ds⟩ ⟨⟨h,hx,hy⟩,hj⟩
  change x = a at hx
  change y = b at hy
  change j = i at hj
  subst x y j
  exact ⟨ds,h,rfl⟩

end TetrominoDeposition.Shells.LineInput
