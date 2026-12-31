/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/RingSwap.
-/
module
public import TetrominoDeposition.Sh.UprightGrowth.RingFirst

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Sh.Upright.Growth.Turn

open Graphical Cell MoveSearch
open Cell.Competition (Value Board Pair Race Letter distant byCut rows separatedRows opposite
  rows_add rows_mem opposite_mem opposite_parts)

variable {Y : Pair} {Z : Board} {h f : Profile ℝ} {i j k y : ℤ} {v : ℝ}
  {P A B Q C D : List Letter} {z w : Letter} {p : ℤ → Bool}

lemma near_only (z : Letter) (h f : Profile ℝ)
    (g : ∀ j, z.1-1 ≤ j → j ≤ z.1+1 → h j = f j) :
    readRow (3/4) z h z.1 = readRow (3/4) z f z.1 := by
  simp only [readRow,ite_true,g z.1 (by omega) (by omega),
    g (z.1-1) le_rfl (by omega),g (z.1+1) (by omega) le_rfl]

lemma far_read (g : distant z w) (h : Profile ℝ) :
    readRow (3/4) z (readRow (3/4) w h) = readRow (3/4) w (readRow (3/4) z h) := by
  unfold distant at g
  have away (h : Profile ℝ) (w : Letter) {i : ℤ} (hi : i ≠ w.1) : readRow (3/4) w h i = h i :=
    row_other (3/4) h w.2 hi
  funext j
  by_cases hj : j = z.1
  · subst j
    rw [away _ w (by omega : z.1 ≠ w.1)]
    exact near_only _ _ _ fun _ _ _ => away _ _ (by omega)
  by_cases hk : j = w.1
  · subst j
    rw [away _ z hj]
    exact (near_only _ _ _ fun _ _ _ => away _ _ (by omega)).symm
  rw [away _ z hj,away _ w hk,away _ w hk,away _ z hj]

lemma spread_away (Z : Board) (w : Letter) (hi : i < w.1-1 ∨ w.1+1 < i) :
    MoveSearch.spread (3/4) Z w.1 w.2 i = Z i := by
  simp [MoveSearch.spread,show i ≠ w.1 by omega,show i ≠ w.1-1 by omega,show i ≠ w.1+1 by omega]

lemma spread_near (z : Letter) (Z W : Board) (j : ℤ)
    (hi : Z z.1 = W z.1) (hj : Z j = W j) :
    MoveSearch.spread (3/4) Z z.1 z.2 j = MoveSearch.spread (3/4) W z.1 z.2 j := by
  simp only [MoveSearch.spread,hi,hj]

lemma far_spread (g : distant z w) (Z : Board) :
    MoveSearch.spread (3/4) (MoveSearch.spread (3/4) Z z.1 z.2) w.1 w.2 = MoveSearch.spread (3/4) (MoveSearch.spread (3/4) Z w.1 w.2) z.1 z.2 := by
  unfold distant at g
  funext j
  by_cases hj : j < w.1-1 ∨ w.1+1 < j
  · rw [spread_away _ w hj]
    exact (spread_near z _ Z j (spread_away _ w (by omega)) (spread_away _ w hj)).symm
  have hi : j < z.1-1 ∨ z.1+1 < j := by omega
  rw [spread_away _ z hi]
  exact spread_near w _ Z j (spread_away _ z (by omega)) (spread_away _ z hi)

lemma far_act (g : distant z w) (Y : Pair) :
    act (3/4) (act (3/4) Y z.1 z.2) w.1 w.2 = act (3/4) (act (3/4) Y w.1 w.2) z.1 z.2 := by
  simp only [act,far_spread g]

/-! ### One exchange -/

lemma far_before (g : distant z w) (Z : Board)
    (hb : byCut z (nextCut (3/4) Z k w.1 w.2)) : byCut z k := by
  unfold byCut at *
  unfold distant at g
  unfold nextCut at hb
  split_ifs at hb <;> omega

lemma far_exclusive (g : distant z w) (hz : byCut z k) (hw : byCut w k) : False := by
  unfold distant at g
  unfold byCut at *
  omega

lemma far_tie (g : distant z w) (A B : List Letter) (y : ℤ) (v : ℝ) :
    tieAt y v (A ++ z::w::B) = tieAt y v (A ++ w::z::B) := by
  simp only [tieAt,List.foldr_append,List.foldr_cons,far_read g]

lemma joins.at_second (hy : 1 ≤ y) (g : distant z w) (h : joins y v (A ++ [w]) z B) :
    byCut z (ringRace y (tieAt y v (A ++ w::z::B)) A).cut := by
  have hh := h.at_cut hy
  rw [List.append_assoc,List.singleton_append,race_last] at hh
  exact far_before g _ hh

lemma far_early (g : distant z w) (A B : List Letter) (y : ℤ) (v : ℝ) :
    joined y v A (z::w::B) ↔ joined y v A (w::z::B) := by
  simp only [joined,List.foldr_cons,far_read g]

lemma far_late (g : distant z w) (A B : List Letter) (y : ℤ) (v : ℝ) :
    joined y v ((A ++ [z]) ++ [w]) B ↔ joined y v ((A ++ [w]) ++ [z]) B := by
  simp only [joined,pair_last,far_act g,List.foldr_append,List.foldr_cons,List.foldr_nil,far_read g]

lemma far_across (hy : 1 ≤ y) (g : distant z w) (A B : List Letter) (v : ℝ) :
    joins y v A z (w::B) ↔ joins y v (A ++ [w]) z B := by
  constructor
  · intro h
    have hn := (far_early g A B y v).not.mp h.1
    refine ⟨?_,(far_late g A B y v).mp h.2.next⟩
    intro hs
    have hw : joins y v A w (z::B) := ⟨hn,hs⟩
    have hz := h.at_cut hy
    rw [far_tie g] at hz
    exact far_exclusive g hz (hw.at_cut hy)
  · intro h
    refine ⟨fun he => h.1 ((far_early g A B y v).mp he).next,?_⟩
    by_contra hn
    have hw : joins y v (A ++ [z]) w B := ⟨hn,(far_late g A B y v).mpr h.2⟩
    have hz := h.at_second hy g
    rw [far_tie g.symm] at hz
    exact far_exclusive g hz (hw.at_second hy g.symm)

lemma move_word (hy : 1 ≤ y) (hg : ∀ w ∈ D, distant z w) (A B : List Letter) (v : ℝ) :
    joins y v (A ++ D) z B ↔ joins y v A z (D ++ B) := by
  induction D generalizing A with
  | nil => simp
  | cons w D ih =>
    have hw := hg w (by simp)
    rw [show A ++ w::D = (A ++ [w]) ++ D by simp,List.cons_append]
    exact (ih (fun v hv => hg v (List.mem_cons_of_mem _ hv)) _).trans
      (far_across hy hw A _ v).symm

/-! ### Words with the same action -/

structure SameAction (A B : List Letter) : Prop where
  read : ∀ h, A.foldr (readRow (3/4)) h = B.foldr (readRow (3/4)) h
  actOn : ∀ Y, applyPair (3/4) Y A = applyPair (3/4) Y B

lemma apply_two (Y : Pair) (A B : List Letter) :
    applyPair (3/4) Y (A ++ B) = applyPair (3/4) (applyPair (3/4) Y A) B := by
  rw [applyPair,List.foldl_append]
  rfl

lemma SameAction.refl (A : List Letter) : SameAction A A := ⟨fun _ => rfl,fun _ => rfl⟩

lemma SameAction.trans (s : SameAction A B) (t : SameAction B C) : SameAction A C :=
  ⟨fun h => (s.read h).trans (t.read h),fun Y => (s.actOn Y).trans (t.actOn Y)⟩

lemma SameAction.append (s : SameAction A B) (t : SameAction C D) :
    SameAction (A ++ C) (B ++ D) := by
  constructor
  · intro h
    rw [List.foldr_append,List.foldr_append,t.read,s.read]
  · intro Y
    rw [apply_two,apply_two,s.actOn,t.actOn]

lemma SameAction.cons (s : SameAction A B) (z : Letter) : SameAction (z::A) (z::B) :=
  (SameAction.refl [z]).append s

lemma SameAction.split (s : SameAction A B) (t : SameAction C D) (y : ℤ) (v : ℝ) :
    joined y v A C ↔ joined y v B D := by
  simp only [joined,t.read,s.read,s.actOn]

lemma SameAction.first (s : SameAction A B) (t : SameAction C D) (z : Letter) (y : ℤ) (v : ℝ) :
    joins y v A z C ↔ joins y v B z D :=
  and_congr (s.split (t.cons z) y v).not ((s.append (.refl [z])).split t y v)

lemma far_swap (g : distant z w) (A : List Letter) : SameAction (z::w::A) (w::z::A) := by
  refine ⟨fun h => far_read g _,fun Y => ?_⟩
  change applyPair (3/4) (act (3/4) (act (3/4) Y z.1 z.2) w.1 w.2) A =
    applyPair (3/4) (act (3/4) (act (3/4) Y w.1 w.2) z.1 z.2) A
  rw [far_act g]

lemma pass_word (z : Letter) (g : ∀ w ∈ A, distant z w) (B : List Letter) :
    SameAction (z :: (A ++ B)) (A ++ z :: B) := by
  induction A with
  | nil => exact .refl _
  | cons w A ih =>
    exact (far_swap (g w (by simp)) _).trans
      ((ih (fun v hv => g v (List.mem_cons_of_mem _ hv))).cons w)

lemma sort_parts (hs : separatedRows p A) :
    SameAction A (rows p A ++ rows (opposite p) A) := by
  induction A with
  | nil => exact .refl _
  | cons z A ih =>
    have ht := (ih (hs.sub fun _ h => List.mem_cons_of_mem _ h)).cons z
    cases he : p z.1 with
    | true =>
      have hp : p z.1 = true := he
      simpa [Cell.Competition.rows,Cell.Competition.opposite,hp] using ht
    | false =>
      have g : ∀ w ∈ rows p A, distant z w := by
        intro w hw
        exact hs z (by simp) w (List.mem_cons_of_mem _ (rows_mem hw).1)
          (by rw [he,(rows_mem hw).2]; decide)
      simpa [Cell.Competition.rows,Cell.Competition.opposite,he] using ht.trans (pass_word z g _)

lemma sort_tail (hs : separatedRows p (A ++ z::B)) :
    SameAction (rows (opposite p) A ++ B) (rows p B ++ rows (opposite p) (A ++ B)) := by
  have ht : separatedRows p (rows (opposite p) A ++ B) := by
    apply hs.sub
    intro l hl
    rcases List.mem_append.mp hl with hl|hl
    · exact List.mem_append_left _ (opposite_mem hl).1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hl)
  have he := sort_parts ht
  rw [rows_add,rows_add (opposite p), (opposite_parts p A).1,
    (opposite_parts p A).2,List.nil_append,← rows_add] at he
  exact he

/-- The first common ring of a word is that of its sorted form. -/
lemma sorted_first (hy : 1 ≤ y) (hp : p z.1 = true) (hs : separatedRows p (A ++ z::B))
    (P Q : List Letter) (v : ℝ) :
    joins y v (P ++ A) z (B ++ Q) ↔
      joins y v (P ++ rows p A) z (rows p B ++ rows (opposite p) (A ++ B) ++ Q) := by
  have ha : separatedRows p A := hs.sub fun _ h => List.mem_append_left _ h
  have g : ∀ w ∈ rows (opposite p) A, distant z w := by
    intro w hw
    exact hs z (by simp) w (List.mem_append_left _ (opposite_mem hw).1)
      (by rw [hp,(opposite_mem hw).2]; decide)
  have hl := ((SameAction.refl P).append (sort_parts ha)).first (.refl (B ++ Q)) z y v
  rw [← List.append_assoc,move_word hy g,← List.append_assoc (rows (opposite p) A)] at hl
  exact hl.trans ((SameAction.refl _).first ((sort_tail hs).append (.refl Q)) z y v)

end TetrominoDeposition.Sh.Upright.Growth.Turn
