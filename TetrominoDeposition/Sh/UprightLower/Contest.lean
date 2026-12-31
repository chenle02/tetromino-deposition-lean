/- Le Chen. I6. Adapted from Sh/Lower/Contest. Book, Chapter 20. -/
module
public import TetrominoDeposition.Sh.MoveGainTarget
public import TetrominoDeposition.Sh.UprightLowerTarget
public import TetrominoDeposition.Cell.IncrementLine
public import TetrominoDeposition.Cell.FirstSharedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

def price (a : ℤ) : ℝ := (a:ℝ) / 4

def flatEnd : Profile ℝ := fun j => 0 * (j:ℝ)
def read (W : List Letter) := W.foldr (MoveSearch.readRow (3/4)) flatEnd
def contest (y : ℤ) (a : ℝ) (U : List Letter) : Race :=
  (U.map fun z => (some z.1,z.2)).foldl (MoveSearch.send (3/4)) (beginRace y a)

lemma contest_last (y : ℤ) (a : ℝ) (U : List Letter) (i : ℤ) (e : Bool) :
    contest y a (U ++ [(i,e)]) = MoveSearch.send (3/4) (contest y a U) (some i,e) := by
  simp only [contest, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

lemma pair_eval (y : ℤ) (a : ℝ) (W : List Letter) :
    MoveSearch.applyPair (3/4) (start y a) W =
      ⟨MoveSearch.search (3/4) 0 0 W, MoveSearch.search (3/4) y a W⟩ := by
  have aux (p : Pair) (w : List Letter) : MoveSearch.applyPair (3/4) p w =
      ⟨w.foldl (fun Z z => MoveSearch.spread (3/4) Z z.1 z.2) p.left,
       w.foldl (fun Z z => MoveSearch.spread (3/4) Z z.1 z.2) p.right⟩ := by
    induction w generalizing p with
    | nil => rfl
    | cons z w ih => exact ih (MoveSearch.act (3/4) p z.1 z.2)
  exact aux (start y a) W

lemma contest_eq (y : ℤ) (a : ℝ) (W : List Letter) :
    (contest y a W).original =
      ⟨MoveSearch.search (3/4) 0 0 W, MoveSearch.search (3/4) y a W⟩ := by
  rw [← pair_eval]
  induction W using List.reverseRecOn with
  | nil => rfl
  | append_singleton W z ih =>
    obtain ⟨i,e⟩ := z
    rw [contest_last,MoveSearch.applyPair,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact congrArg (fun Y => MoveSearch.act (3/4) Y i e) ih

def state (d : ℤ) (L : ℕ) (y : ℤ) (a : ℝ) (U : List Launch) : Race :=
  U.foldl (MoveSearch.boxSend (3/4) d L) (beginRace y a)

lemma state_eq (d : ℤ) (L : ℕ) (y : ℤ) (a : ℝ) (U : List Launch) :
    let p := state d L y a U
    let q := contest y a (keepOrdinary U)
    p.original = q.original ∧ p.cut = q.cut := by
  induction U using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton U z ih =>
    obtain ⟨i,e⟩ := z
    simp only [state, keepOrdinary, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at ih ⊢
    cases i with
    | none => simpa only [MoveSearch.boxSend, Option.map_none, List.append_nil] using ih
    | some i =>
      simp only [Option.map_some, contest_last, MoveSearch.boxSend, MoveSearch.send, ih.1, ih.2,
        and_self]

lemma state_dom (hg : MoveGain) {y : ℤ} (hy : 1 ≤ y) (a : ℝ) (d : ℤ) (L : ℕ)
    [NeZero L] (U : List Launch) : Dominates (state d L y a U) := by
  have h := (hg (3/4) y hy 0 a d L U).2.2.1
  simpa only [state,runPair,zero_mul,sub_zero] using h

lemma contest_order (hg : MoveGain) {y : ℤ} (hy : 1 ≤ y) (a : ℝ) (U : List Letter) :
    Ordered (contest y a U).original (contest y a U).cut := by
  let W : List Launch := U.map fun z => (some z.1,z.2)
  have h := (state_dom hg hy a 0 1 W).1
  obtain ⟨h₀,h₁⟩ := state_eq 0 1 y a W
  have hW : keepOrdinary W = U := by
    clear h h₀ h₁
    unfold W keepOrdinary
    induction U with
    | nil => rfl
    | cons z s ih => simp only [List.map_cons, List.filterMap_cons, Option.map_some, ih]
  rwa [h₀,h₁,hW] at h

lemma contest_values (hd : MoveDuality) (y : ℤ) (a : ℝ) (U : List Letter) (h : Profile ℝ) :
    let Y := (contest y a U).original
    let H := U.foldr (MoveSearch.readRow (3/4)) h
    evaluates Y.left h (H 0) ∧ evaluates Y.right h (a + H y) := by
  dsimp only
  rw [contest_eq]
  exact ⟨by simpa only [zero_add] using hd.1 (3/4) U 0 0 h,hd.1 (3/4) U y a h⟩

end TetrominoDeposition.Sh.Upright.Ties
