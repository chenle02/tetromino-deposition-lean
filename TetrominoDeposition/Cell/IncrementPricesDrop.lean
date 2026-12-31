/-
Le Chen. The wait count, part 3: after deleting the launch of the first change of colour, both
boundary sites have the same finite score and one of them attains the maximum. Book, Chapters
13 and 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesEarly

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {y a k i : ℤ} {e : Bool} {U V : List Letter}

/-- E:fixed-necessary for a field split into the launches U after a time and
V before it, latest first. The race over U starts from the two sources. -/
def nearTie (y a : ℤ) (U V : List Letter) : Prop :=
  let p := ordinaryRun y ((a:ℝ)-0*y) U
  let h := V.foldr readRow (fun j => 0*(j:ℝ))
  ∃ c : ℝ, score p.original p.cut = (c : Value) ∧ score p.original (p.cut+1) = (c : Value) ∧
    evaluates (score p.original) h (c + max (h p.cut) (h (p.cut+1)))

/-- The prefix race started at the two sources attains at most the full
scores of the word. -/
lemma race_le (y : ℤ) (b : ℝ) (U : List Letter) (h : Profile ℝ) (j : ℤ) :
    score (ordinaryRun y b U).original j + (h j : Value) ≤
      ((max (U.foldr readRow h 0) (b + U.foldr readRow h y) : ℝ) : Value) := by
  have e : (ordinaryRun y b U).original = ⟨search 0 0 U,search y b U⟩ := by
    rw [← pair_entries, ordinaryRun, line_projection]
    change applyPair (start y b) (keepOrdinary (liftWord U)) = _
    rw [lift_keep]
  rw [e]
  have h₀ := (evaluate_search U 0 0 h).2 ⟨j,rfl⟩
  have h₁ := (evaluate_search U y b h).2 ⟨j,rfl⟩
  rw [zero_add] at h₀
  change max (search 0 0 U j) (search y b U j) + (h j : Value) ≤ _
  rcases le_total (search 0 0 U j) (search y b U j) with g|g
  · rw [max_eq_right g]
    exact h₁.trans (WithBot.coe_le_coe.2 (le_max_right _ _))
  · rw [max_eq_left g]
    exact h₀.trans (WithBot.coe_le_coe.2 (le_max_left _ _))

/-- The first change at a tie is sticky, at one of the two sites next to the
cut before it. The cut moves by at most one, and the field without that launch
satisfies `nearTie`. -/
theorem turn_dropped (hy : 1 ≤ y) (ht : turns y 0 U (i,e) V) (ha : tied y a (U ++ (i,e)::V)) :
    let c := (ordinaryRun y ((a:ℝ)-0*y) U).cut
    let c' := (ordinaryRun y ((a:ℝ)-0*y) (U ++ [(i,e)])).cut
    e = true ∧ (i = c ∨ i = c+1) ∧ (c' = c ∨ c' = c+1) ∧ nearTie y a U V := by
  intro c c'
  have g := physical_contact (w:=liftWord U) (v:=liftWord V) hy
    (by simpa only [lift_keep] using ht) (a:ℝ)
  dsimp only at g
  rw [lift_keep, lift_keep] at g
  have hx : (U ++ (i,e)::V).foldr readRow (fun j => 0*(j:ℝ)) 0 =
      (U ++ (i,e)::V).foldr readRow (fun j => 0*(j:ℝ)) y - 0*(y:ℝ) + a := by
    rw [zero_mul, sub_zero]; exact ha
  have g := g hx.le (by rw [← hx]; linarith)
  rw [← hx, sub_self] at g
  have hs : suffixHeight 0 (liftWord V) = V.foldr readRow (fun j => 0*(j:ℝ)) := by
    rw [suffixHeight, lift_keep]
  rw [hs] at g
  change contact (ordinaryRun y ((a:ℝ)-0*y) U) i e _ _ 0 at g
  obtain ⟨he,hi,_,s,hxs,h₀,h₁,hz,_⟩ := g
  rw [add_zero] at h₁
  have hc : c' = 2*c+1-i := by
    simp only [c', ordinary_last]; exact (hz rfl).1
  refine ⟨he,hi,by omega,s,h₀,h₁,?_⟩
  let h := V.foldr readRow (fun j => 0*(j:ℝ))
  -- the total after deletion is at most the total before it
  have hmono := subword_row (List.Sublist.append (List.Sublist.refl U)
    (List.sublist_cons_self (i,e) V)) (fun j => 0*(j:ℝ))
  have up : ∀ j, score (ordinaryRun y ((a:ℝ)-0*y) U).original j + (h j : Value) ≤
      ((s + max (h c) (h (c+1)) : ℝ) : Value) := by
    intro j
    refine (race_le y ((a:ℝ)-0*y) U h j).trans (WithBot.coe_le_coe.2 ?_)
    have m₀ := hmono 0
    have m₁ := hmono y
    rw [List.foldr_append] at m₀ m₁
    have hb : s + h (2*c+1-i) ≤ s + max (h c) (h (c+1)) := by
      rcases hi with hi|hi
      · have : 2*c+1-i = c+1 := by change i = c at hi; omega
        rw [this]; gcongr; exact le_max_right _ _
      · have : 2*c+1-i = c := by change i = c+1 at hi; omega
        rw [this]; gcongr; exact le_max_left _ _
    refine max_le ?_ ?_
    · exact m₀.trans (hxs.le.trans hb)
    · have : (a:ℝ)-0*y + U.foldr readRow h y ≤
          (U ++ (i,e)::V).foldr readRow (fun j => 0*(j:ℝ)) 0 := by
        rw [hx]; linarith
      exact this.trans (hxs.le.trans hb)
  refine ⟨?_,by rintro _ ⟨j,rfl⟩; exact up j⟩
  rcases le_total (h c) (h (c+1)) with g|g
  · refine ⟨c+1,?_⟩
    change score _ (c+1) + (h (c+1) : Value) = _
    rw [show score (ordinaryRun y ((a:ℝ)-0*y) U).original (c+1) = _ from h₁, ← WithBot.coe_add]
    exact congrArg _ (by rw [show max (h c) (h (c+1)) = h (c+1) from max_eq_right g])
  · refine ⟨c,?_⟩
    change score _ c + (h c : Value) = _
    rw [show score (ordinaryRun y ((a:ℝ)-0*y) U).original c = _ from h₀, ← WithBot.coe_add]
    exact congrArg _ (by rw [show max (h c) (h (c+1)) = h c from max_eq_left g])

end Competition

end TetrominoDeposition.Cell
