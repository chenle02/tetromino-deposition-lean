/-
Le Chen. Carry the one-unit lead to the end of the enlarged word. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.Advance

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell.Competition

private lemma price_board (hd : MoveDuality) (y : ℤ) (b : ℝ) (U : List Letter) :
    evaluates (Cell.Competition.score (MoveSearch.applyPair 1 (start y b) U)) flatEnd
      (MoveSearch.priced 1 y 0 b U) := by
  have h := evaluate_max (hd.1 1 U 0 0 flatEnd) (hd.1 1 U y b flatEnd)
  rw [zero_add,add_comm b] at h
  rw [pair_eval]
  change evaluates _ flatEnd (max (read U 0) (read U y - 0 * (y:ℝ) + b))
  rw [zero_mul,sub_zero]
  exact h

private lemma pay_final (hd : MoveDuality) (hg : MoveGain) {y a : ℤ} (hy : 1 ≤ y)
    {d : ℤ} {L : ℕ} [NeZero L] {A : List Launch} {x : ℝ}
    (ht : flatTie y a (keepOrdinary A)) (hx : read (keepOrdinary A) 0 = x)
    (h : Ahead (state d L y a A) flatEnd x) :
    1 ≤ MoveSearch.gain 1 d L y 0 a A := by
  have he : (state d L y a A).enlarged =
      MoveSearch.applyPair 1 (start (y+1) a) (MoveSearch.moved 1 d L (runPair y 0 a) A) := by
    simpa only [state,runPair,beginRace,zero_mul,sub_zero] using (hg 1 y hy 0 a d L A).2.1
  have ho : MoveSearch.priced 1 y 0 a (keepOrdinary A) = x := by
    have e : read (keepOrdinary A) 0 = read (keepOrdinary A) y + a := ht
    change max (read (keepOrdinary A) 0) (read (keepOrdinary A) y - 0 * (y:ℝ) + a) = x
    rw [zero_mul,sub_zero,← e,max_self,hx]
  obtain ⟨j,_,hj⟩ := h
  rw [he] at hj
  rw [MoveSearch.gain,ho,le_sub_iff_add_le,add_comm (1:ℝ)]
  exact WithBot.coe_le_coe.mp (hj.trans (evaluates_le (price_board hd _ _ _) j))

private lemma carry_wins (hd : MoveDuality) {y a : ℤ} {A W : List Launch} {x : ℝ}
    (ht : flatTie y a (keepOrdinary (A ++ W)))
    (hx : read (keepOrdinary (A ++ W)) 0 = x) (d : ℤ) (L : ℕ) :
    Wins (state d L y a A).original (read (keepOrdinary W)) x := by
  have hk : keepOrdinary (A ++ W) = keepOrdinary A ++ keepOrdinary W :=
    by simp only [keepOrdinary,List.filterMap_append]
  rw [hk] at ht hx
  rw [(state_eq d L y a A).1,← hx]
  exact win_prefix hd ht

/-- An ordinary launch extends an optimal suffix. An extra launch
leaves its original value unchanged and can only improve the enlarged board. -/
lemma pay_ahead (hd : MoveDuality) (hg : MoveGain) {y a : ℤ} (hy : 1 ≤ y)
    {d : ℤ} {L : ℕ} [NeZero L] {A W : List Launch} {x : ℝ}
    (ht : flatTie y a (keepOrdinary (A ++ W))) (hx : read (keepOrdinary (A ++ W)) 0 = x)
    (h : Ahead (state d L y a A) (read (keepOrdinary W)) x) :
    1 ≤ MoveSearch.gain 1 d L y 0 a (A ++ W) := by
  induction W generalizing A with
  | nil =>
    rw [List.append_nil] at ht hx ⊢
    exact pay_final hd hg hy ht hx h
  | cons z W ih =>
    have eq : (A ++ [z]) ++ W = A ++ z :: W := by rw [List.append_assoc,List.singleton_append]
    rw [← eq]
    refine ih (A := A ++ [z]) (by rwa [eq]) (by rwa [eq]) ?_
    have es : state d L y a (A ++ [z]) = MoveSearch.boxSend 1 d L (state d L y a A) z := by
      simp only [state,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [es]
    obtain ⟨o,e⟩ := z
    cases o with
    | none =>
      obtain ⟨j,hj,hh⟩ := h
      let p := state d L y a A
      exact ⟨j,hj,hh.trans (add_le_add (floor_act p.enlarged (boxAssign d L p.cut none) e j)
        le_rfl)⟩
    | some i =>
      exact Ahead.next (i := i) (e := e) (h := read (keepOrdinary W))
        (carry_wins hd ht hx d L) (state_dom hg hy a d L A).1 h

end TetrominoDeposition.Sh.Lower
