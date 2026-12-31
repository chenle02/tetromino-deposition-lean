/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathUnique

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripPath

variable {n : Counts} {b : Bits} {s t r T : Time} {w : Set Time}
  {x y z a d q : ℤ} {l cs : List ℤ}

/-- The data above a cut, from the same word. -/
def upper (n : Counts) (b : Bits) (T : Time) (l : List ℤ) (r : Time) (z k : ℤ) :=
  ∃ p e : List ℤ, Route n (marks b) r 0 (Ioc r T) p z k ∧ l = p ++ e

lemma unique (h : upper n b T l r x q) (h' : upper n b T l r z d) :
    x = z ∧ q = d := by
  obtain ⟨_,_,hr,he⟩ := h
  obtain ⟨_,_,hr',he'⟩ := h'
  exact agree hr hr' (he.symm.trans he')

lemma section_weight (hst : s ≤ t) (ht : t ≤ T)
    (h : upper n b T l s x q) (h' : upper n b T l t z d) :
    q-d ∈ weightsAt n (marks b) s t x z := by
  obtain ⟨p,e,hp,rfl⟩ := h
  obtain ⟨y,c,f,i,j,hc,hf,hpe,hq⟩ := cut_route hst ht hp
  have hu : upper n b T (p ++ e) t y j :=
    ⟨c,f ++ e,hc,by rw [hpe,List.append_assoc]⟩
  obtain ⟨rfl,rfl⟩ := unique h' hu
  rw [hq,add_sub_cancel_right]
  exact ⟨f,hf⟩

lemma sections (h : Route n (marks b) 0 0 (Ioc 0 T) l x q) :
    ∃ X Q : Time → ℤ, (∀ r ≤ T, upper n b T l r (X r) (Q r)) ∧
      X 0 = x ∧ Q 0 = q ∧ X T = 0 ∧ Q T = 0 := by
  have hs (r : Time) : ∃ z d, r ≤ T → upper n b T l r z d := by
    by_cases hr : r ≤ T
    · obtain ⟨z,p,e,_,d,hp,_,he,_⟩ := cut_route bot_le hr h
      exact ⟨z,d,fun _ => ⟨p,e,hp,he⟩⟩
    · exact ⟨0,0,fun he => (hr he).elim⟩
  choose X Q hu using hs
  have hb : upper n b T l 0 x q := ⟨l,[],h,by simp⟩
  have ht : upper n b T l T 0 0 := ⟨[],l,.stop (by simp),rfl⟩
  have h₀ := unique (hu 0 bot_le) hb
  exact ⟨X,Q,hu,h₀.1,h₀.2,unique (hu T le_rfl) ht⟩

end StripPath

end TetrominoDeposition.Cell
