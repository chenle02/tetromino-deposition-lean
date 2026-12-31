/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/RingFirst.
-/
module
public import TetrominoDeposition.Sh.UprightGrowth.RingPay
public import TetrominoDeposition.Cell.InterleavedTurnClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Sh.Upright.Growth.Turn

open Graphical Cell MoveSearch
open Cell.Competition (Value Board Pair Race Launch Letter shared sharedAt evaluates start
  source Aligned LeftAt RightAt imageSite beginRace runPair keepOrdinary boxAssign account)

variable {Y V : Pair} {Z : Board} {h : Profile ℝ} {i j k y : ℤ} {e : Bool}
  {x r a v b : ℝ} {A B C D E : List Letter} {z z' : Letter} {p : Race} {d : ℤ} {L : ℕ}

def tiltLine (v : ℝ) : Profile ℝ := fun j => v * (j : ℝ)

/-- Both searches can maximize at one site at this cut of the word. The test uses no price. -/
def joined (y : ℤ) (v : ℝ) (A B : List Letter) : Prop :=
  let f := B.foldr (readRow (3/4)) (tiltLine v)
  let H := A.foldr (readRow (3/4)) f
  shared (applyPair (3/4) (start y 0) A) f (H 0) (H y)

/-- The ring z is the first one after which they can. -/
def joins (y : ℤ) (v : ℝ) (A : List Letter) (z : Letter) (B : List Letter) : Prop :=
  ¬ joined y v A (z::B) ∧ joined y v (A ++ [z]) B

lemma pair_last (Y : Pair) (A : List Letter) (z : Letter) :
    applyPair (3/4) Y (A ++ [z]) = act (3/4) (applyPair (3/4) Y A) z.1 z.2 := by
  rw [applyPair,List.foldl_append]
  rfl

lemma shift_ring (Z : Board) (a : ℝ) (i : ℤ) (e : Bool) (j : ℤ) :
    MoveSearch.spread (3/4) (fun l => Z l + (a:Value)) i e j = MoveSearch.spread (3/4) Z i e j + (a:Value) := by
  by_cases hj : j = i
  · subst j
    rw [at_launch,at_launch,add_right_comm]
  · simp only [MoveSearch.spread,ite_eq_right hj]
    split
    · rw [add_right_comm (Z i),max_add_add_right]
    · rfl

lemma search_price (y : ℤ) (a : ℝ) (A : List Letter) :
    search (3/4) y a A = fun j => search (3/4) y 0 A j + (a:Value) := by
  induction A using List.reverseRecOn with
  | nil =>
    funext j
    by_cases hh : j = y <;> simp [search,source,hh]
  | append_singleton A z ih =>
    have hs (r : ℝ) : search (3/4) y r (A ++ [z]) = MoveSearch.spread (3/4) (search (3/4) y r A) z.1 z.2 := by
      rw [search,List.foldl_append]
      rfl
    rw [hs,hs,ih]
    funext j
    exact shift_ring _ _ _ _ _

lemma joined_price (y : ℤ) (v a : ℝ) (A B : List Letter) :
    let f := B.foldr (readRow (3/4)) (tiltLine v)
    let H := A.foldr (readRow (3/4)) f
    shared (applyPair (3/4) (start y a) A) f (H 0) (H y + a) ↔ joined y v A B := by
  dsimp only
  unfold joined
  rw [pair_entries,pair_entries]
  unfold shared sharedAt
  apply exists_congr
  intro j
  dsimp only
  rw [search_price y a]
  rw [add_right_comm _ (a:Value),WithBot.coe_add,
    WithBot.add_right_inj (by simp : (a:Value) ≠ ⊥)]

lemma both_exact (y : ℤ) (a : ℝ) (A : List Letter) (f : Profile ℝ) :
    evaluates (applyPair (3/4) (start y a) A).left f (A.foldr (readRow (3/4)) f 0) ∧
    evaluates (applyPair (3/4) (start y a) A).right f (A.foldr (readRow (3/4)) f y + a) := by
  rw [pair_entries]
  refine ⟨?_,?_⟩
  · simpa only [zero_add] using evaluate_search (3/4) A 0 0 f
  · simpa only [add_comm] using evaluate_search (3/4) A y a f

lemma joined.next (g : joined y v A (z::B)) : joined y v (A ++ [z]) B := by
  rcases z with ⟨i,e⟩
  unfold joined at *
  dsimp only [List.foldr_cons] at *
  rw [pair_last,List.foldr_append,List.foldr_cons,List.foldr_nil]
  obtain ⟨hl,hr⟩ := both_exact y 0 A (readRow (3/4) (i,e) (B.foldr (readRow (3/4)) (tiltLine v)))
  rw [add_zero] at hr
  exact shared_ahead g hl hr

lemma joined.after (g : joined y v A (C ++ B)) : joined y v (A ++ C) B := by
  induction C generalizing A with
  | nil => simpa using g
  | cons z C ih =>
    rw [show A ++ z::C = (A ++ [z]) ++ C by simp]
    exact ih g.next

lemma apart_first (hy : 1 ≤ y) (v : ℝ) (B : List Letter) : ¬ joined y v [] B := by
  rintro ⟨j,hj,hk⟩
  by_cases h0 : j = 0
  · have hn : j ≠ y := by omega
    simp [applyPair,start,hn] at hk
  · simp [applyPair,start,h0] at hj

lemma first_join (hy : 1 ≤ y) (g : joined y v A B) :
    ∃ C z D, A = C ++ z::D ∧ joins y v C z (D ++ B) := by
  induction A using List.reverseRecOn generalizing B with
  | nil => exact (apart_first hy v B g).elim
  | append_singleton A z ih =>
    by_cases h : joined y v A (z::B)
    · obtain ⟨C,z',D,rfl,hD⟩ := ih h
      exact ⟨C,z',D ++ [z],by simp,by simpa using hD⟩
    · exact ⟨A,z,[],rfl,h,g⟩

lemma joins.no_later (g : joins y v A z B) (hg : joins y v C z' D)
    (hC : C = A ++ E) (hE : z::B = E ++ z'::D) : E = [] := by
  subst C
  cases E with
  | nil => rfl
  | cons l E =>
    cases List.cons.inj hE with
    | intro hl hE =>
      have h := g.2
      rw [hE] at h
      have ht := h.after
      rw [List.append_assoc,List.singleton_append,hl] at ht
      exact (hg.1 ht).elim

lemma joins.unique (g : joins y v A z B) (hg : joins y v C z' D)
    (hw : A ++ z::B = C ++ z'::D) : A = C ∧ z = z' ∧ B = D := by
  have h : A = C := by
    rcases List.append_eq_append_iff.mp hw with ⟨E,he,hE⟩|⟨E,he,hE⟩
    · rw [g.no_later hg he hE,List.append_nil] at he
      exact he.symm
    · rw [hg.no_later g he hE,List.append_nil] at he
      exact he
  subst C
  exact ⟨rfl,List.cons.inj (List.append_cancel_left hw)⟩

/-- The two states around the ring, at any price. -/
lemma joins.states (g : joins y v A (i,e) B) (a : ℝ) :
    let Y := applyPair (3/4) (start y a) A
    let f := B.foldr (readRow (3/4)) (tiltLine v)
    let H := (A ++ (i,e)::B).foldr (readRow (3/4)) (tiltLine v)
    evaluates Y.left (readRow (3/4) (i,e) f) (H 0) ∧
    evaluates Y.right (readRow (3/4) (i,e) f) (H y + a) ∧
    ¬ shared Y (readRow (3/4) (i,e) f) (H 0) (H y + a) ∧
    shared (act (3/4) Y i e) f (H 0) (H y + a) := by
  intro Y f H
  have hH : H = A.foldr (readRow (3/4)) (readRow (3/4) (i,e) f) := by
    simp only [H,List.foldr_append,List.foldr_cons,f]
  obtain ⟨hl,hr⟩ := both_exact y a A (readRow (3/4) (i,e) f)
  rw [hH]
  refine ⟨hl,hr,mt (joined_price y v a A ((i,e)::B)).mp g.1,?_⟩
  have h := (joined_price y v a (A ++ [(i,e)]) B).mpr g.2
  rw [pair_last,List.foldr_append] at h
  exact h

/-- One extra ring after the first common site, away from the edge of the
box and before the next ring near z, gives at least 3/4. -/
theorem ring_gain (hy : 1 ≤ y) (hv : 0 ≤ v) (b : ℝ) (w R T : List Launch)
    (g : joins y v (keepOrdinary w) (i,e) (keepOrdinary (R ++ (none,true)::T)))
    (hR : ∀ z ∈ R, ∀ j, z.1 = some j → i+2 < j ∨ j+2 < i)
    (hd : d+1 ≤ i) (hd' : i+2 ≤ d+L) :
    let W := w ++ (some i,e)::(R ++ (none,true)::T)
    let H := (keepOrdinary W).foldr (readRow (3/4)) (tiltLine v)
    H 0 < H y - v*y + b → H y - v*y + b < H 0 + 1/4 →
    H 0 + 3/4 ≤ priced (3/4) (y+1) v b (moved (3/4) d L (runPair y v b) W) := by
  intro W H hx hr
  let S := R ++ ((none,true):Launch)::T
  let p := w.foldl (boxSend (3/4) d L) (runPair y v b)
  have hp : p.original = applyPair (3/4) (start y (b-v*y)) (keepOrdinary w) :=
    original_word (3/4) d L (runPair y v b) w
  have hW : keepOrdinary W = keepOrdinary w ++ (i,e)::keepOrdinary S := by
    simp [W,S,keepOrdinary]
  have ha : Aligned p.original p.enlarged p.cut :=
    align_box (p := runPair y v b) d L (Cell.Competition.aligned_start y hy _) w
  obtain ⟨hl,hq,hn,hs⟩ := g.states (b-v*y)
  rw [← hW] at hl hq hn hs
  have e₀ : H y + (b-v*y) = H y - v*y + b := by ring
  change evaluates _ _ (H y + (b-v*y)) at hq
  change ¬ shared _ _ (H 0) (H y + (b-v*y)) at hn
  change shared _ _ (H 0) (H y + (b-v*y)) at hs
  rw [e₀,← hp] at hq hn hs
  rw [← hp] at hl
  have ll : onLattice p.original.left 0 := by
    rw [hp,pair_entries]; exact lattice_search 0 0 _
  have lr : onLattice p.original.right (b-v*y) := by
    rw [hp,pair_entries]; exact lattice_search y _ _
  obtain ⟨hc,hj,hm⟩ := vacancy_shared ha hx (gap_of_shared ll lr hx hr hs) hl hq hn hs
  let q := send (3/4) p (some i,e)
  change (i = q.cut ∨ i = q.cut+2) at hc
  obtain ⟨l,hf⟩ := extra_point (d := d) (L := L) hx R T q (tiltLine v)
    (aligned_send p ha (some i,e))
    (fun z hz => ⟨fun h => by have := hR z hz _ h; omega,
      fun h => by have := hR z hz _ h; omega⟩)
    (by omega) (by omega) (evaluate_spread i e hl) (evaluate_spread i e hq) hj hm
  have he : W.foldl (boxSend (3/4) d L) (runPair y v b) = S.foldl (boxSend (3/4) d L) q := by
    rw [List.foldl_append]
    rfl
  change _ ≤ (S.foldl (boxSend (3/4) d L) q).enlarged.left (l+1) + _ at hf
  rw [← he,enlarged_word] at hf
  have hg := price_account (3/4) (y+1) v b v (b-v*y) (moved (3/4) d L (runPair y v b) W)
    (by push_cast; ring)
  refine WithBot.coe_le_coe.mp ((hf.trans ?_).trans (hg.2 ⟨l+1,rfl⟩))
  apply le_max_of_le_left
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  change v*(l:ℝ) ≤ v*(((l+1:ℤ)):ℝ)
  push_cast
  linarith

/-! ### The place of the first common ring, at the price of a tie -/

def ringRace (y : ℤ) (a : ℝ) (A : List Letter) : Race :=
  (A.map fun z => ((some z.1,z.2) : Launch)).foldl (boxSend (3/4) 0 0) (beginRace y a)

lemma race_last (y : ℤ) (a : ℝ) (A : List Letter) (z : Letter) :
    ringRace y a (A ++ [z]) = send (3/4) (ringRace y a A) (some z.1,z.2) := by
  rw [ringRace,List.map_append,List.foldl_append]
  rfl

lemma keep_lift (A : List Letter) :
    keepOrdinary (A.map fun z => ((some z.1,z.2) : Launch)) = A := Cell.Competition.lift_keep A

def tieAt (y : ℤ) (v : ℝ) (A : List Letter) : ℝ :=
  let H := A.foldr (readRow (3/4)) (tiltLine v)
  H 0 - H y

lemma joins.at_cut (hy : 1 ≤ y) (g : joins y v A z B) :
    Cell.Competition.byCut z (ringRace y (tieAt y v (A ++ z::B)) A).cut := by
  rcases z with ⟨i,e⟩
  let a := tieAt y v (A ++ (i,e)::B)
  let p := ringRace y a A
  have hp : p.original = applyPair (3/4) (start y a) A := by
    have h := original_word (3/4) 0 0 (beginRace y a) (A.map fun z => ((some z.1,z.2) : Launch))
    rw [keep_lift] at h
    exact h
  have ha : Aligned p.original p.enlarged p.cut :=
    align_box (p := beginRace y a) 0 0 (Cell.Competition.aligned_start y hy _) _
  obtain ⟨hl,hr,hn,j,hj⟩ := g.states a
  have e₀ : (A ++ (i,e)::B).foldr (readRow (3/4)) (tiltLine v) y + a =
      (A ++ (i,e)::B).foldr (readRow (3/4)) (tiltLine v) 0 := by unfold a tieAt; ring
  rw [e₀,← hp] at hr hn hj
  rw [← hp] at hl
  obtain ⟨-,hc,hm⟩ := first_shared hl hr hn hj
  obtain ⟨c₁,c₂⟩ := beside_cut ha (sub_self _).ge (fun _ _ l m _ _ h => by linarith) hc
  exact hm.elim (fun h => .inl (c₁ h).1) (fun h => .inr (c₂ h).1)

end TetrominoDeposition.Sh.Upright.Growth.Turn
