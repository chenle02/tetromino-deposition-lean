/-
Le Chen. Preserving lifted visits and rewards through a common suffix. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairTarget
public import TetrominoDeposition.Ring.Walk

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

variable {M : ℕ} {x y z q r : ℤ} {zs : List ℤ}

/-- A replacement walk retains both endpoints and every visited lift,
including the output lift. Its reward may increase. -/
def WalkAbove (w : List (Letter M)) (x : ℤ) (zs : List ℤ) (y q : ℤ) : Prop :=
  ∃ vs t, Walk w x vs y t ∧ q ≤ t ∧ ∀ b ∈ x :: zs, b ∈ x :: vs

lemma Edge.prepend_above {a : Letter M} {w : List (Letter M)}
    (he : Edge a x z r) (hw : WalkAbove w z zs y (q-r)) :
    WalkAbove (a :: w) x (z :: zs) y q := by
  obtain ⟨vs,t,hp,ht,hs⟩ := hw
  refine ⟨z :: vs,t+r,?_,by omega,?_⟩
  · rw [Walk]
    exact ⟨z,r,vs,rfl,he,by rwa [add_sub_cancel_right]⟩
  · intro b hb
    rcases List.mem_cons.mp hb with e | h
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (hs b h)

/-- In backwards order, scan u and insert a stay before scanning w. -/
lemma walk_insert_stay (a : Letter M) (u w : List (Letter M))
    (hw : Walk (u ++ w) x zs y q) : WalkAbove (u ++ (a :: w)) x zs y q := by
  induction u generalizing x zs q with
  | nil =>
    rw [List.nil_append] at hw ⊢
    obtain ⟨r,he,hr⟩ := stay_edge a x
    refine ⟨x :: zs,q+r,?_,by omega,fun _ hb => List.mem_cons_of_mem _ hb⟩
    rw [Walk]
    exact ⟨x,r,zs,rfl,he,by rw [add_sub_cancel_right]; exact hw⟩
  | cons b u ih =>
    rw [List.cons_append,Walk] at hw
    obtain ⟨z,r,vs,rfl,he,hv⟩ := hw
    exact he.prepend_above (ih hv)

end TetrominoDeposition.Ring
