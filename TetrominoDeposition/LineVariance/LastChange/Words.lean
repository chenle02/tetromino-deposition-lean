/-
Le Chen. T:line-variance, the ordinary and enlarged words.
Append a single ordinary launch after a prescribed block of extra
marks, or compute the effect of either block at the end of a prefix.
-/
module

public import TetrominoDeposition.LineVariance.LastChange.Insertion

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.LastChange.Path

open Graphical EveryJar SelectedGain

def state (d p : ℤ) (W : List JarLetter) : JarState :=
  W.foldl back (jarStart d p, 0)

def enlarged (d p : ℤ) (w : List JarLaunch) : JarBoard :=
  jarSearch (jarStart (d+1) p) (jarLineWord (jarStart d p, 0) w)

def block (A D : List JarLetter) (z : JarLetter) (b : Bool) (e : Mark) : List JarLaunch :=
  A.map ordinary ++ (extras b z.2 e).map (fun g => (none, g)) ++ D.map ordinary

theorem search_snoc (P : JarBoard) (W : List JarLetter) (z : JarLetter) :
    jarSearch P (W ++ [z]) = jarSpread z.2 (jarSearch P W) z.1 := by
  unfold jarSearch
  rw [List.foldl_append]
  rfl

theorem state_snoc (d p : ℤ) (W : List JarLetter) (z : JarLetter) :
    state d p (W ++ [z]) =
      (jarSpread z.2 (state d p W).1 z.1,
       jarNextCut z.2 (state d p W).1 (state d p W).2 z.1) := by
  unfold state
  rw [List.foldl_append]
  rfl

theorem scores (d p : ℤ) (W : List JarLetter) :
    (state d p W).1 = jarSearch (jarStart d p) W := by
  induction W using List.reverseRecOn with
  | nil => rfl
  | append_singleton W z ih => rw [state_snoc, search_snoc, ← ih]

theorem line_append (s : JarState) (U V : List JarLaunch) :
    jarLineWord s (U ++ V) = jarLineWord s U ++ jarLineWord (U.foldl jarRead s) V := by
  induction U generalizing s with
  | nil => rfl
  | cons z U ih => simp only [List.cons_append, jarLineWord, List.foldl_cons, ih]

theorem enlarged_append (d p : ℤ) (U V : List JarLaunch) :
    enlarged d p (U ++ V) =
      jarSearch (enlarged d p U) (jarLineWord (U.foldl jarRead (jarStart d p, 0)) V) := by
  unfold enlarged jarSearch
  rw [line_append, List.foldl_append]

theorem ordinary_fold (d p : ℤ) (W : List JarLetter) :
    (W.map ordinary).foldl jarRead (jarStart d p, 0) = state d p W :=
  List.foldl_map

theorem block_fold (d p : ℤ) (A D : List JarLetter) (z : JarLetter) (b : Bool) (e : Mark) :
    (block A D z b e).foldl jarRead (jarStart d p, 0) = state d p (A ++ D) := by
  unfold block state
  rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_map,
    List.foldl_map, List.foldl_map]
  cases b <;> rfl

theorem block_snoc (d p : ℤ) (A D : List JarLetter) (z : JarLetter) (b : Bool)
    (e : Mark) (w : JarLetter) :
    enlarged d p (block A (D ++ [w]) z b e) =
    copyScore (state d p (A ++ D)).1 (state d p (A ++ D)).2 w.1 w.2
      (enlarged d p (block A D z b e)) := by
  have h : block A (D ++ [w]) z b e = block A D z b e ++ [ordinary w] := by
    simp only [block, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  rw [h, enlarged_append, block_fold]
  rfl

theorem departure_block (d p : ℤ) (W : List JarLetter) (z : JarLetter) (e : Mark) :
    let s := state d p W
    let B := enlarged d p (W.map ordinary)
    enlarged d p (block W [z] z false e) =
      copyScore s.1 s.2 z.1 z.2 (insertScore s.1 s.2 z.2 B) := by
  have h : block W [z] z false e = W.map ordinary ++ [(none, z.2), ordinary z] := by
    rw [block, List.append_assoc]
    rfl
  rw [h, enlarged_append, ordinary_fold]
  rfl

theorem ordinary_snoc (d p : ℤ) (W : List JarLetter) (z : JarLetter) :
    enlarged d p ((W ++ [z]).map ordinary) =
      copyScore (state d p W).1 (state d p W).2 z.1 z.2 (enlarged d p (W.map ordinary)) := by
  rw [List.map_append, enlarged_append, ordinary_fold]
  rfl

theorem extra_pair (d p : ℤ) (U : List JarLetter) (g e : Mark) :
    let s := state d p U
    enlarged d p (U.map ordinary ++ [(none,e), (none,g)]) =
      insertScore s.1 s.2 g (insertScore s.1 s.2 e (enlarged d p (U.map ordinary))) := by
  rw [enlarged_append, ordinary_fold]
  rfl

theorem wait_block (d p : ℤ) (W : List JarLetter) (z : JarLetter) (e : Mark) :
    let s := state d p W
    let r := state d p (W ++ [z])
    let B := enlarged d p (W.map ordinary)
    enlarged d p (block (W ++ [z]) [] z true e) =
      insertScore r.1 r.2 z.2 (insertScore r.1 r.2 e (copyScore s.1 s.2 z.1 z.2 B)) := by
  have h : block (W ++ [z]) [] z true e =
      (W ++ [z]).map ordinary ++ [(none,e), (none,z.2)] := by
    rw [block, List.map_nil, List.append_nil]
    rfl
  rw [h, extra_pair, ordinary_snoc]

theorem at_image (hi : RaceImage) {d p : ℤ} (hd : 1 ≤ d) {W : List JarLetter}
    {x u : ℤ} (hu : (state d p W).1 x = (u : WithBot ℤ)) :
    (u : WithBot ℤ) ≤ enlarged d p (W.map ordinary) (jarImage (state d p W).2 x) := by
  have h := (hi d hd p (W.map ordinary)).2 x
  rw [ordinary_fold, hu] at h
  exact h

end TetrominoDeposition.LineVariance.LastChange.Path
