/-
Le Chen. Endpoint prices and visit restrictions under insertion and deletion. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.PairDelete

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

variable {M L : ℕ} {v : Option Visit} {s : ℝ}

lemma sight_mono {x : ℤ} {zs vs : List ℤ} (hv : sight v x zs)
    (h : ∀ b ∈ x :: zs, b ∈ x :: vs) : sight v x vs := by
  cases v with
  | none => exact True.intro
  | some t =>
    obtain ⟨I,c,d⟩ := t
    rw [sight] at hv ⊢
    obtain ⟨hx,b,hb,hd⟩ := hv
    exact ⟨hx,b,h b hb,hd⟩

lemma wins_of_walkAbove {f g : Surface M} {w : List (Letter M)}
    {x y q : ℤ} {zs : List ℤ} (hv : sight v x zs) (ht : s < f x + (q : ℝ) + g y)
    (hm : WalkAbove w.reverse x zs y q) : wins v f g s w := by
  obtain ⟨vs,r,hp,hq,hs⟩ := hm
  have hr : (q : ℝ) ≤ r := Int.cast_le.mpr hq
  exact ⟨x,(vs,y,r),hp,sight_mono hv hs,ht.trans_le (add_le_add (add_le_add le_rfl hr) le_rfl)⟩

private lemma reverse_middle (u p w : List (Letter M)) :
    (u ++ p ++ w).reverse = w.reverse ++ (p.reverse ++ u.reverse) := by
  simp only [List.reverse_append,List.append_assoc]

lemma wins_insert (a : Letter M) {f g : Surface M} {u w : List (Letter M)}
    (h : wins v f g s (u ++ w)) : wins v f g s (u ++ [a] ++ w) := by
  obtain ⟨x,⟨zs,y,q⟩,hp,hv,ht⟩ := h
  change Walk (u ++ w).reverse x zs y q at hp
  rw [List.reverse_append] at hp
  refine wins_of_walkAbove (x := x) (zs := zs) (y := y) (q := q) hv ht ?_
  rw [reverse_middle,List.reverse_singleton,List.singleton_append]
  exact walk_insert_stay a w.reverse u.reverse hp

lemma wins_delete_unused {a : Letter (2*L)} (ha : 5 ≤ L ∨ (3 ≤ L ∧ isCell a.2))
    {f g : Surface (2*L)} {u w : List (Letter (2*L))}
    (h : wins v f g s (u ++ [a,duplicate a] ++ w)) :
    wins v f g s (u ++ [a] ++ w) ∨ wins v f g s (u ++ [duplicate a] ++ w) := by
  obtain ⟨x,⟨zs,y,q⟩,hp,hv,ht⟩ := h
  change Walk (u ++ [a,duplicate a] ++ w).reverse x zs y q at hp
  rw [reverse_middle] at hp
  change Walk (w.reverse ++ (duplicate a :: a :: u.reverse)) x zs y q at hp
  rcases walk_delete_unused (a := a) ha w.reverse u.reverse hp with hl | hr
  · left
    refine wins_of_walkAbove (x := x) (zs := zs) (y := y) (q := q) hv ht ?_
    rw [reverse_middle,List.reverse_singleton,List.singleton_append]
    exact hl
  · right
    refine wins_of_walkAbove (x := x) (zs := zs) (y := y) (q := q) hv ht ?_
    rw [reverse_middle,List.reverse_singleton,List.singleton_append]
    exact hr

end TetrominoDeposition.Ring
