/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/RingJoin.
-/
module

public import TetrominoDeposition.Sh.MoveGain
public import TetrominoDeposition.Cell.FirstSharedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Sh.Upright.Growth.Turn

open Graphical Cell MoveSearch
open Cell.Competition (Value Board Pair Race Launch Letter shared sharedAt evaluates start
  source Aligned LeftAt RightAt imageSite beginRace runPair keepOrdinary)

variable {Y V : Pair} {Z : Board} {h : Profile ℝ} {i j k y : ℤ} {e : Bool}
  {x r a v b : ℝ} {A B C D : List Letter} {z : Letter} {p : Race}

/-- Follow one maximizing decision, in any board and at any shift. -/
lemma ring_walk (i j : ℤ) (e : Bool) (h : Profile ℝ) :
    ∃ (l : ℤ) (g : ℝ), readRow (3/4) (i,e) h j = h l + g ∧
      ∀ (W : Board) (c i' : ℤ), (j = i → i' = i+c) →
        W (j+c) + (g : Value) ≤ MoveSearch.spread (3/4) W i' e (l+c) := by
  by_cases hi : j = i
  swap
  · refine ⟨j,0,by rw [row_other (3/4) h e hi,add_zero],fun W c i' _ => ?_⟩
    rw [WithBot.coe_zero,add_zero]
    exact spread_floor _ _ _ _ _
  subst j
  have stay (he : readRow (3/4) (i,e) h i = h i + 1) :
      ∃ (l : ℤ) (g : ℝ), readRow (3/4) (i,e) h i = h l + g ∧
        ∀ (W : Board) (c i' : ℤ), (i = i → i' = i+c) →
          W (i+c) + (g : Value) ≤ MoveSearch.spread (3/4) W i' e (l+c) := by
    refine ⟨i,1,he,fun W c i' hc => ?_⟩
    rw [hc rfl,at_launch]
    exact le_rfl
  cases e with
  | false => exact stay (by simp [readRow])
  | true =>
    have move (l : ℤ) (hl : l = i-1 ∨ l = i+1) (he : readRow (3/4) (i,true) h i = h l + 3/4) :
        ∃ (l : ℤ) (g : ℝ), readRow (3/4) (i,true) h i = h l + g ∧
          ∀ (W : Board) (c i' : ℤ), (i = i → i' = i+c) →
            W (i+c) + (g : Value) ≤ MoveSearch.spread (3/4) W i' true (l+c) := by
      refine ⟨l,3/4,he,fun W c i' hc => ?_⟩
      rw [hc rfl,at_neighbor (3/4) W (show l+c = i+c-1 ∨ l+c = i+c+1 by omega)]
      exact le_max_right _ _
    have ht : readRow (3/4) (i,true) h i = max (h i+1) (max (h (i-1) + 3/4) (h (i+1) + 3/4)) := by
      simp [readRow]
    rcases max_choice (h i+1) (max (h (i-1) + 3/4) (h (i+1) + 3/4)) with he|he
    · exact stay (ht.trans he)
    rcases max_choice (h (i-1) + 3/4) (h (i+1) + 3/4) with hl|hl
    · exact move (i-1) (.inl rfl) (ht.trans (he.trans hl))
    · exact move (i+1) (.inr rfl) (ht.trans (he.trans hl))

/-- The walk for a board at the sites themselves. -/
lemma walk_here {l : ℤ} {g : ℝ} (he : readRow (3/4) (i,e) h j = h l + g)
    (hw : ∀ (W : Board) (c i' : ℤ), (j = i → i' = i+c) →
      W (j+c) + (g : Value) ≤ MoveSearch.spread (3/4) W i' e (l+c)) (W : Board) :
    W j + (readRow (3/4) (i,e) h j : Value) ≤ MoveSearch.spread (3/4) W i e l + (h l : Value) := by
  have g' := hw W 0 i (by simp)
  simp only [add_zero] at g'
  rw [he,← value_shift]
  exact add_le_add g' le_rfl

lemma step_shared {l : ℤ} {g : ℝ} (he : readRow (3/4) (i,e) h j = h l + g)
    (hw : ∀ (W : Board) (c i' : ℤ), (j = i → i' = i+c) →
      W (j+c) + (g : Value) ≤ MoveSearch.spread (3/4) W i' e (l+c))
    (hl : evaluates Y.left (readRow (3/4) (i,e) h) x)
    (hr : evaluates Y.right (readRow (3/4) (i,e) h) r)
    (hj : sharedAt Y (readRow (3/4) (i,e) h) x r j) : sharedAt (act (3/4) Y i e) h x r l :=
  ⟨le_antisymm ((evaluate_spread i e hl).2 ⟨l,rfl⟩) (hj.1.symm.trans_le (walk_here he hw _)),
    le_antisymm ((evaluate_spread i e hr).2 ⟨l,rfl⟩) (hj.2.symm.trans_le (walk_here he hw _))⟩

lemma shared_ahead (g : shared Y (readRow (3/4) (i,e) h) x r)
    (hl : evaluates Y.left (readRow (3/4) (i,e) h) x)
    (hr : evaluates Y.right (readRow (3/4) (i,e) h) r) : shared (act (3/4) Y i e) h x r := by
  obtain ⟨j,hj⟩ := g
  obtain ⟨l,q,he,hw⟩ := ring_walk i j e h
  exact ⟨l,step_shared he hw hl hr hj⟩

/-! ### The first common site -/

/-- What a first common site at j means for the ring at i. In the first
case the left path moves to j and the right path waits there. In the second
the left path waits and the right path moves. -/
def leftMoves (Y : Pair) (h : Profile ℝ) (x r : ℝ) (i j : ℤ) : Prop :=
  Y.left i + ((3/4:ℝ):Value) + (h j : Value) = (x : Value) ∧
  Y.right j + (h j : Value) = (r : Value) ∧
  Y.left j < Y.left i + ((3/4:ℝ):Value) ∧ Y.right i + ((3/4:ℝ):Value) < Y.right j

def rightMoves (Y : Pair) (h : Profile ℝ) (x r : ℝ) (i j : ℤ) : Prop :=
  Y.left j + (h j : Value) = (x : Value) ∧
  Y.right i + ((3/4:ℝ):Value) + (h j : Value) = (r : Value) ∧
  Y.left i + ((3/4:ℝ):Value) < Y.left j ∧ Y.right j < Y.right i + ((3/4:ℝ):Value)

lemma first_shared (hl : evaluates Y.left (readRow (3/4) (i,e) h) x)
    (hr : evaluates Y.right (readRow (3/4) (i,e) h) r)
    (hn : ¬ shared Y (readRow (3/4) (i,e) h) x r)
    (hj : sharedAt (act (3/4) Y i e) h x r j) :
    e = true ∧ (j = i-1 ∨ j = i+1) ∧ (leftMoves Y h x r i j ∨ rightMoves Y h x r i j) := by
  obtain ⟨h₁,h₂⟩ := hj
  have up (l : ℤ) (Z : Board) (c : ℝ) (g : evaluates Z (readRow (3/4) (i,e) h) c) :
      Z l + (readRow (3/4) (i,e) h l : Value) ≤ (c : Value) := g.2 ⟨l,rfl⟩
  have here (hi : j ≠ i) (a₁ : Y.left j + (h j : Value) = (x : Value))
      (a₂ : Y.right j + (h j : Value) = (r : Value)) : False :=
    hn ⟨j,by rw [row_other (3/4) h e hi]; exact a₁,by rw [row_other (3/4) h e hi]; exact a₂⟩
  have there (a : ℝ) (hh : h j + a ≤ readRow (3/4) (i,e) h i)
      (a₁ : Y.left i + ((a:ℝ):Value) + (h j : Value) = (x : Value))
      (a₂ : Y.right i + ((a:ℝ):Value) + (h j : Value) = (r : Value)) : False := by
    rw [value_shift] at a₁ a₂
    have g := WithBot.coe_le_coe.mpr hh
    exact hn ⟨i,le_antisymm (up i _ _ hl) (a₁.symm.trans_le (add_le_add le_rfl g)),
      le_antisymm (up i _ _ hr) (a₂.symm.trans_le (add_le_add le_rfl g))⟩
  simp only [act] at h₁ h₂
  by_cases hi : j = i
  · subst j
    rw [at_launch] at h₁ h₂
    exact (there 1 (row_stay (3/4) h i e) h₁ h₂).elim
  by_cases hc : e = true ∧ (j = i-1 ∨ j = i+1)
  swap
  · rw [at_other (3/4) _ hi (by grind)] at h₁ h₂
    exact (here hi h₁ h₂).elim
  obtain ⟨rfl,hc⟩ := hc
  refine ⟨rfl,hc,?_⟩
  have hm := row_move (3/4) h hc
  rw [at_neighbor (3/4) _ hc] at h₁ h₂
  rcases le_or_gt (Y.left i + ((3/4:ℝ):Value)) (Y.left j) with g₁|g₁ <;>
    rcases le_or_gt (Y.right i + ((3/4:ℝ):Value)) (Y.right j) with g₂|g₂
  · rw [max_eq_left g₁] at h₁
    rw [max_eq_left g₂] at h₂
    exact (here hi h₁ h₂).elim
  · rw [max_eq_left g₁] at h₁
    rw [max_eq_right g₂.le] at h₂
    refine .inr ⟨h₁,h₂,lt_of_le_of_ne g₁ fun he => ?_,g₂⟩
    exact there (3/4) hm (he ▸ h₁) h₂
  · rw [max_eq_right g₁.le] at h₁
    rw [max_eq_left g₂] at h₂
    refine .inl ⟨h₁,h₂,g₁,lt_of_le_of_ne g₂ fun he => ?_⟩
    exact there (3/4) hm h₁ (he ▸ h₂)
  · rw [max_eq_right g₁.le] at h₁
    rw [max_eq_right g₂.le] at h₂
    exact (there (3/4) hm h₁ h₂).elim

/-- A positive difference of the two scores is at least δ. For δ = 0
this is no condition. For the actual price it follows from the quarter lattice. -/
def gapRule (Y : Pair) (δ : ℝ) : Prop :=
  ∀ (i j : ℤ) (l m : ℝ), Y.left i = (l : Value) → Y.right j = (m : Value) → l < m → l + δ ≤ m

lemma finite_part {a : Value} {c d : ℝ} (g : a + (c : Value) = (d : Value)) :
    ∃ s : ℝ, a = (s : Value) ∧ s + c = d := by
  cases a using WithBot.recBotCoe with
  | bot => simp at g
  | coe s => exact ⟨s,rfl,by exact_mod_cast g⟩

/-- The first common site and the ring are the two sites at the cut. -/
lemma beside_cut (ha : Aligned Y V k) (hd : 0 ≤ r - x) (hg : gapRule Y (r-x))
    (hj : j = i-1 ∨ j = i+1) :
    (leftMoves Y h x r i j → i = k ∧ j = k+1) ∧
    (rightMoves Y h x r i j → i = k+1 ∧ j = k) := by
  have right_of (l : ℤ) {s m : ℝ} (hs : Y.left l = (s : Value)) (hm : Y.right l = (m : Value))
      (h : k < l) : s < m := by
    rcases (ha.2 l h).1 with e|e
    · simp [hs] at e
    · rw [hs,hm] at e; exact_mod_cast e
  have left_of (l : ℤ) {s : Value} {m : ℝ} (hs : Y.left l = s) (hm : Y.right l = (m : Value))
      (h : s < (m : Value)) : k < l := by
    by_contra hle
    have g := (ha.1 l (by omega)).1
    rw [hs,hm] at g
    exact absurd h (not_lt.mpr g)
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    obtain ⟨s',hs',e₁⟩ := finite_part h₁
    obtain ⟨s,hs,rfl⟩ := finite_part hs'
    obtain ⟨m,hm,e₂⟩ := finite_part h₂
    have hj' : k < j := by
      refine left_of j rfl hm (h₃.trans_le ?_)
      rw [hs]
      exact_mod_cast (show s + 3/4 ≤ m by linarith)
    have hi' : i ≤ k := by
      by_contra hlt
      rcases (ha.2 i (by omega)).1 with e|e
      · simp [hs] at e
      cases hq : Y.right i using WithBot.recBotCoe with
      | bot => simp [hq] at e
      | coe q =>
        have g := hg i i s q hs hq (right_of i hs hq (by omega))
        rw [hq,hm] at h₄
        have : q + 3/4 < m := by exact_mod_cast h₄
        linarith
    omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    obtain ⟨s,hs,e₁⟩ := finite_part h₁
    obtain ⟨m',hm',e₂⟩ := finite_part h₂
    obtain ⟨m,hm,rfl⟩ := finite_part hm'
    have hi' : k < i := by
      refine left_of i rfl hm ?_
      rw [hs] at h₃
      have : Y.left i + ((3/4:ℝ):Value) < (m : Value) + ((3/4:ℝ):Value) :=
        h₃.trans_le (by exact_mod_cast (show s ≤ m + 3/4 by linarith))
      exact lt_of_add_lt_add_right this
    have hj' : j ≤ k := by
      by_contra hlt
      rcases (ha.2 j (by omega)).1 with e|e
      · simp [hs] at e
      cases hq : Y.right j using WithBot.recBotCoe with
      | bot => simp [hq] at e
      | coe q =>
        have g := hg j j s q hs hq (right_of j hs hq (by omega))
        rw [hq,hm] at h₄
        have : q < m + 3/4 := by exact_mod_cast h₄
        linarith
    omega

/-- After the first common site the vacancy is at that site, and the
left search of the enlarged system has reached it with the same score. -/
lemma vacancy_shared (ha : Aligned p.original p.enlarged p.cut) (hd : x < r)
    (hg : gapRule p.original (r-x))
    (hl : evaluates p.original.left (readRow (3/4) (i,e) h) x)
    (hr : evaluates p.original.right (readRow (3/4) (i,e) h) r)
    (hn : ¬ shared p.original (readRow (3/4) (i,e) h) x r)
    (hs : shared (act (3/4) p.original i e) h x r) :
    let q := send (3/4) p (some i,e)
    (i = q.cut ∨ i = q.cut+2) ∧ sharedAt q.original h x r (q.cut+1) ∧
      (x : Value) ≤ q.enlarged.left (q.cut+1) + (h (q.cut+1) : Value) := by
  intro q
  obtain ⟨j,hj⟩ := hs
  obtain ⟨rfl,hc,hm⟩ := first_shared hl hr hn hj
  obtain ⟨c₁,c₂⟩ := beside_cut (h := h) ha (sub_nonneg.mpr hd.le) hg hc
  have hq : q.cut = nextCut (3/4) (Cell.Competition.score p.original) p.cut i true := rfl
  rcases hm with hm|hm
  · obtain ⟨hi,hj'⟩ := c₁ hm
    obtain ⟨h₁,h₂,-,-⟩ := hm
    have e : q.cut = p.cut := by
      rw [hq,nextCut,ite_eq_right,ite_eq_right (by omega)]
      rintro ⟨-,-,-,hle⟩
      rw [(ha.1 _ le_rfl).score_eq,(ha.2 _ (by omega)).score_eq] at hle
      rw [← hj',← hi] at hle
      have hx := add_le_add hle (le_refl (h j : Value))
      rw [h₁,h₂] at hx
      exact absurd (WithBot.coe_le_coe.mp hx) (not_le.mpr hd)
    rw [e]
    refine ⟨.inl hi,hj' ▸ hj,?_⟩
    rw [← h₁,← hj']
    refine add_le_add ?_ le_rfl
    change _ ≤ MoveSearch.spread (3/4) p.enlarged.left (imageSite p.cut i) true j
    rw [show imageSite p.cut i = i from ite_eq_left (by omega),at_neighbor (3/4) _ hc]
    exact (add_le_add (ha.1 i (by omega)).2 le_rfl).trans (le_max_right _ _)
  · obtain ⟨hi,hj'⟩ := c₂ hm
    obtain ⟨h₁,h₂,-,-⟩ := hm
    have e : q.cut + 1 = p.cut := by
      rw [hq,nextCut,ite_eq_right (by omega),ite_eq_left]
      · omega
      refine ⟨rfl,hi,?_⟩
      rw [(ha.1 _ le_rfl).score_eq,(ha.2 _ (by omega)).score_eq,← hi,← hj']
      obtain ⟨s,hs,e₁⟩ := finite_part h₁
      obtain ⟨m,hm,e₂⟩ := finite_part h₂
      rw [hs,hm]
      exact_mod_cast (show s < m by linarith)
    rw [e]
    refine ⟨.inr (by omega),hj' ▸ hj,?_⟩
    rw [← h₁,← hj']
    exact add_le_add ((ha.1 j (by omega)).2.trans (spread_floor _ _ _ _ _)) le_rfl

end TetrominoDeposition.Sh.Upright.Growth.Turn
