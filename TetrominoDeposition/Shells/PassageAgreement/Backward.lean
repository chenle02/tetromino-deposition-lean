/-
Le Chen. Realizing each physical route as a history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Prepend

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

variable {n : Counts} {b : Cell.Bits} {a : Layer} {s : Time} {i y q : ℤ} {cs : List ℤ}

/-- A route is realized by a history with the same word, end and reward.
The unused record may be chosen independently of all the route data. -/
lemma of_route (hn : regular n) (u : Cell.RecordZ) (ha : IsLayer none a)
    (hs : a ≤ pre s) (h : Route n (Cell.marks b) s i (window a s) cs y q) :
    ∃ ds : List Decision, (path a s i ds).Valid (axis n b u) none ∧
      (path a s i ds).word = cs ∧ (path a s i ds).finish = y ∧
      (path a s i ds).reward = q := by
  induction cs generalizing a i y q with
  | nil =>
    cases h with
    | stop hnone =>
      exact ⟨[],(empty_iff hn).mpr ⟨ha,hs,hnone⟩,rfl,rfl,rfl⟩
  | cons c cs ih =>
    cases h with
    | @step _ _ r j g _ _ _ z hr fire hit last read tail =>
      obtain ⟨hfire,rfl⟩ := fire
      rw [Cell.marks,(Cell.cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
      subst j
      rw [← window_post] at tail
      have hend := post_le_pre.mpr hr.1
      obtain ⟨ds,hv,hword,hfin,hrew⟩ := ih (post_layer r) hend tail
      let d := action n b i r c
      refine ⟨d :: ds,valid_cons hn ha hr hfire last read hv,?_,?_,?_⟩
      · rw [word_cons]
        exact congrArg (List.cons c) hword
      · exact (finish_post (d := d) hend).trans hfin
      · rw [reward_cons,sub_self]
        exact congrArg (weight (Cell.cell (colour n b i r)) 0 c + ·) hrew

end TetrominoDeposition.Shells.PassageAgreement
