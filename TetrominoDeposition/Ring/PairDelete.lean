/-
Le Chen. Delete the unused edge without losing any visited lift. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairSeparation
public import TetrominoDeposition.Ring.PairWalk

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

variable {L : ℕ} {a : Letter (2*L)} {x y q : ℤ} {zs : List ℤ}

private lemma drop_repeat {t z : ℤ} {vs : List ℤ} (ht : t ∈ z :: z :: vs) :
    t ∈ z :: vs := by
  rcases List.mem_cons.mp ht with e | h
  · exact List.mem_cons.mpr (.inl e)
  · exact h

private lemma pair_head (ha : 5 ≤ L ∨ (3 ≤ L ∧ isCell a.2))
    {w : List (Letter (2*L))} (hw : Walk (duplicate a :: a :: w) x zs y q) :
    WalkAbove (a :: w) x zs y q ∨ WalkAbove (duplicate a :: w) x zs y q := by
  rw [Walk] at hw
  obtain ⟨z,r,vs,rfl,hd,hv⟩ := hw
  rw [Walk] at hv
  obtain ⟨i,s,us,rfl,he,hu⟩ := hv
  rcases pair_unused ha hd he with ⟨hz,hr⟩ | ⟨hi,hs⟩
  · subst z
    subst r
    refine .inl ⟨i :: us,q,?_,le_rfl,fun _ ht => drop_repeat ht⟩
    rw [Walk]
    exact ⟨i,s,us,rfl,he,by simpa only [sub_zero] using hu⟩
  · subst i
    subst s
    refine .inr ⟨z :: us,q,?_,le_rfl,?_⟩
    · rw [Walk]
      exact ⟨z,r,us,rfl,hd,by simpa only [sub_zero] using hu⟩
    · intro b hb
      rcases List.mem_cons.mp hb with e | h
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem _ (drop_repeat h)

/-- The later launches u are scanned before the pair, with identical
edges on the replacement walk. The earlier launches w remain in place. -/
lemma walk_delete_unused (ha : 5 ≤ L ∨ (3 ≤ L ∧ isCell a.2))
    (u w : List (Letter (2*L))) (hw : Walk (u ++ (duplicate a :: a :: w)) x zs y q) :
    WalkAbove (u ++ (a :: w)) x zs y q ∨ WalkAbove (u ++ (duplicate a :: w)) x zs y q := by
  induction u generalizing x zs q with
  | nil => exact pair_head ha hw
  | cons b u ih =>
    rw [List.cons_append,Walk] at hw
    obtain ⟨z,r,vs,rfl,he,hv⟩ := hw
    rcases ih hv with hl | hr
    · exact .inl (he.prepend_above hl)
    · exact .inr (he.prepend_above hr)

end TetrominoDeposition.Ring
