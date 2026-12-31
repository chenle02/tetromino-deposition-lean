/-
Le Chen. Deleting equal layers of stays. Between sticky launches every site of a box loses the
same number of stays. All searches that stay in the box lose the same total, so the cut and
the first crossing do not change. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.Crossing

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {p q : Race} {h : Profile ℝ} {i j : ℤ} {e : Bool} {x u : ℝ} {k K M : ℕ}
  {v v' w w' A A' : List Launch} {I : Set ℤ} {Z Z' : Board}

/-- The number of launches of the word at the ordinary site j. -/
def visits (j : ℤ) (A : List Launch) : ℕ := A.countP fun a => a.1 = some j

lemma visits_cons (j : ℤ) (a : Launch) (A : List Launch) :
    visits j (a :: A) = visits j A + if a.1 = some j then 1 else 0 := by
  simp [visits,List.countP_cons]

/-- The same sticky launches in the same order. Between them each site of I loses the same
number of stays, and K is the total loss. -/
inductive Thin (I : Set ℤ) : ℕ → List Launch → List Launch → Prop
  | nil : Thin I 0 [] []
  | sticky (z : Option ℤ) {K : ℕ} {w w' : List Launch} :
      Thin I K w w' → Thin I K ((z,true) :: w) ((z,true) :: w')
  | run {k K : ℕ} {A A' w w' : List Launch} :
      (∀ a ∈ A, a.2 = false) → (∀ a ∈ A', a.2 = false) →
      (∀ j ∈ I, visits j A = visits j A' + k) → Thin I K w w' →
      Thin I (k+K) (A ++ w) (A' ++ w')

lemma Thin.append (hw : Thin I k w w') (hv : Thin I K v v') :
    Thin I (k+K) (w ++ v) (w' ++ v') := by
  induction hw with
  | nil => simpa using hv
  | sticky z _ ih => exact ih.sticky z
  | run hA hA' hn _ ih =>
    rw [add_assoc,List.append_assoc,List.append_assoc]
    exact ih.run hA hA' hn

/-- Every search that starts at j and reads the word stays in I. -/
def Within (I : Set ℤ) : List Launch → ℤ → Prop
  | [], j => j ∈ I
  | (some i,true) :: w, j => Within I w j ∧ (j = i → Within I w (i-1) ∧ Within I w (i+1))
  | (some _,false) :: w, j => Within I w j
  | (none,_) :: w, j => Within I w j

lemma Within.mem (hw : Within I w j) : j ∈ I := by
  induction w with
  | nil => exact hw
  | cons z w ih =>
    rcases z with ⟨_|i,_|_⟩
    · exact ih hw
    · exact ih hw
    · exact ih hw
    · exact ih hw.1

lemma within_run (hA : ∀ a ∈ A, a.2 = false) : Within I (A ++ w) j ↔ Within I w j := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have he := hA a List.mem_cons_self
    have ih' := ih fun a ha => hA a (List.mem_cons_of_mem _ ha)
    rcases a with ⟨_|i,e⟩
    · exact ih'
    · change e = false at he
      subst e
      exact ih'

lemma height_run (hA : ∀ a ∈ A, a.2 = false) (v : List Launch) (j : ℤ) :
    suffixHeight u (A ++ v) j = suffixHeight u v j + visits j A := by
  induction A with
  | nil => simp [visits]
  | cons a A ih =>
    have he := hA a List.mem_cons_self
    have ih' := ih fun a ha => hA a (List.mem_cons_of_mem _ ha)
    rw [visits_cons]
    rcases a with ⟨_|i,e⟩
    · change suffixHeight u (A ++ v) j = _
      simp [ih']
    · change e = false at he
      subst e
      change readRow (i,false) (suffixHeight u (A ++ v)) j = _
      by_cases hj : j = i
      · subst j
        simp [readRow,ih']
        ring
      · simp [readRow,ih',hj,Ne.symm hj]

private lemma row_shift {f g : Profile ℝ} {c : ℝ} (h₀ : f i = g i + c)
    (hl : f (i-1) = g (i-1) + c) (hr : f (i+1) = g (i+1) + c) :
    readRow (i,true) f i = readRow (i,true) g i + c := by
  simp only [readRow,ite_true,h₀,hl,hr]
  rw [← max_add_add_right,← max_add_add_right,add_right_comm]

/-- Heights read inside I lose the total number of deleted layers. -/
theorem thin_height (ht : Thin I K w w') (hj : Within I w j) :
    suffixHeight u w j = suffixHeight u w' j + K := by
  induction ht generalizing j with
  | nil => simp
  | sticky z _ ih =>
    rcases z with _|i
    · exact ih hj
    · change readRow (i,true) (suffixHeight u _) j = readRow (i,true) (suffixHeight u _) j + _
      by_cases h : j = i
      · subst j
        obtain ⟨h₀,h₁⟩ := hj
        obtain ⟨hl,hr⟩ := h₁ rfl
        exact row_shift (ih h₀) (ih hl) (ih hr)
      · simp only [readRow,ite_eq_right h]
        exact ih hj.1
  | run hA hA' hn _ ih =>
    have h₀ := (within_run hA).1 hj
    rw [height_run hA,height_run hA',ih h₀,hn _ h₀.mem]
    push_cast
    ring

/-- The first board is the second one plus k. Unreachable sites agree. -/
def Raised (k : ℕ) (Z Z' : Board) : Prop := ∀ j, Z j = Z' j + ((k:ℝ) : Value)

lemma Raised.bot (hz : Raised k Z Z') (j : ℤ) : Z j = ⊥ ↔ Z' j = ⊥ := by
  rw [hz j]
  simp

lemma Raised.le (hz : Raised k Z Z') {i j : ℤ} : Z i ≤ Z j ↔ Z' i ≤ Z' j := by
  rw [hz i,hz j]
  exact WithBot.add_le_add_iff_right (by simp)

lemma Raised.spread (hz : Raised k Z Z') (i : ℤ) (e : Bool) :
    Raised k (spread Z i e) (spread Z' i e) := by
  intro j
  unfold Competition.spread
  split_ifs
  · rw [hz i,add_right_comm]
  · rw [hz i,hz j,max_add_add_right]
  · exact hz j

/-- Two races with the same cut whose ordinary boards differ by k. -/
structure Level (k : ℕ) (p q : Race) : Prop where
  cut : p.cut = q.cut
  left : Raised k p.original.left q.original.left
  right : Raised k p.original.right q.original.right

lemma Level.score (hl : Level k p q) : Raised k (score p.original) (score q.original) := by
  intro j
  unfold Competition.score
  rw [hl.left j,hl.right j,max_add_add_right]

lemma Level.send (hl : Level k p q) (z : Launch) : Level k (send p z) (send q z) := by
  rcases z with ⟨_|i,e⟩
  · exact ⟨hl.cut,hl.left,hl.right⟩
  refine ⟨?_,hl.left.spread i e,hl.right.spread i e⟩
  change nextCut _ _ i e = nextCut _ _ i e
  have hs := hl.score
  unfold nextCut
  rw [hl.cut]
  simp only [ne_eq,hs.bot,hs.le,← not_le]

/-- Sites that a source has reached. -/
def occupied (p : Race) (j : ℤ) : Prop := p.original.left j ≠ ⊥ ∨ p.original.right j ≠ ⊥

/-- After a run of stays each site has gained its number of visits. -/
lemma board_run (hA : ∀ a ∈ A, a.2 = false) (p : Race) :
    (A.foldl send p).cut = p.cut ∧
      (∀ j, (A.foldl send p).original.left j =
        p.original.left j + ((visits j A : ℝ) : Value)) ∧
      ∀ j, (A.foldl send p).original.right j =
        p.original.right j + ((visits j A : ℝ) : Value) := by
  induction A generalizing p with
  | nil => simp [visits]
  | cons a A ih =>
    have he := hA a List.mem_cons_self
    obtain ⟨hc,hl,hr⟩ := ih (fun a ha => hA a (List.mem_cons_of_mem _ ha)) (send p a)
    rcases a with ⟨_|i,e⟩
    · refine ⟨hc,fun j => ?_,fun j => ?_⟩
      · rw [List.foldl_cons,hl,visits_cons]
        simp [send]
      · rw [List.foldl_cons,hr,visits_cons]
        simp [send]
    change e = false at he
    subst e
    have one (Z : Board) (j : ℤ) :
        spread Z i false j + ((visits j A : ℝ) : Value) =
          Z j + ((visits j ((some i,false) :: A) : ℝ) : Value) := by
      rw [visits_cons]
      by_cases hj : j = i
      · subst j
        rw [at_launch,add_assoc]
        congr 1
        rw [← WithBot.coe_one,← WithBot.coe_add]
        simp [add_comm]
      · rw [at_other Z hj (by simp)]
        simp [Ne.symm hj]
    refine ⟨hc.trans ?_,fun j => (hl j).trans (one _ j),fun j => (hr j).trans (one _ j)⟩
    change nextCut (score p.original) p.cut i false = p.cut
    simp [nextCut]

lemma occupied_run (hA : ∀ a ∈ A, a.2 = false) (p : Race) :
    occupied (A.foldl send p) j ↔ occupied p j := by
  obtain ⟨_,hl,hr⟩ := board_run hA p
  simp [occupied,hl,hr]

/-- The cut agrees after the thinned word and the boards differ by the total loss. -/
theorem thin_race (ht : Thin I K w w') (hl : Level k p q)
    (hp : ∀ j, occupied p j → Within I (w ++ v) j) :
    Level (k+K) (w.foldl send p) (w'.foldl send q) ∧
      ∀ j, occupied (w.foldl send p) j → Within I v j := by
  induction ht generalizing p q k with
  | nil => exact ⟨hl,hp⟩
  | @sticky z K w w' _ ih =>
    refine ih (hl.send (z,true)) fun j hj => ?_
    rcases z with _|i
    · exact hp j hj
    have key (Z : Board) (hz : ∀ l, Z l ≠ ⊥ → Within I ((some i,true) :: (w ++ v)) l)
        (hj : spread Z i true j ≠ ⊥) : Within I (w ++ v) j := by
      by_cases hi : j = i
      · subst j
        refine (hz i fun h => hj ?_).1
        rw [at_launch,h]
        rfl
      by_cases hn : j = i-1 ∨ j = i+1
      · rw [at_neighbor Z hn] at hj
        by_cases hb : Z i = ⊥
        · rw [hb,max_eq_left bot_le] at hj
          exact (hz j hj).1
        · obtain ⟨h₁,h₂⟩ := (hz i hb).2 rfl
          rcases hn with rfl|rfl
          · exact h₁
          · exact h₂
      · rw [at_other Z hi fun _ => not_or.mp hn] at hj
        exact (hz j hj).1
    rcases hj with hj|hj
    · exact key _ (fun l h => hp l (Or.inl h)) hj
    · exact key _ (fun l h => hp l (Or.inr h)) hj
  | @run m K A A' w w' hA hA' hn _ ih =>
    rw [List.foldl_append,List.foldl_append,← add_assoc]
    have hp' : ∀ j, occupied p j → Within I (w ++ v) j := fun j hj => by
      have hh := hp j hj
      rw [List.append_assoc] at hh
      exact (within_run hA).1 hh
    obtain ⟨hc,h₁,h₂⟩ := board_run hA p
    obtain ⟨hc',h₁',h₂'⟩ := board_run hA' q
    refine ih ⟨?_,fun j => ?_,fun j => ?_⟩ fun j hj => hp' j ((occupied_run hA p).1 hj)
    · rw [hc,hc',hl.cut]
    · rw [h₁,h₁',hl.left j]
      by_cases hb : p.original.left j = ⊥
      · rw [(hl.left.bot j).1 hb]
        rfl
      rw [hn j (hp' j (Or.inl hb)).mem,add_assoc,add_assoc,← WithBot.coe_add,← WithBot.coe_add]
      congr 2
      push_cast
      ring
    · rw [h₂,h₂',hl.right j]
      by_cases hb : p.original.right j = ⊥
      · rw [(hl.right.bot j).1 hb]
        rfl
      rw [hn j (hp' j (Or.inr hb)).mem,add_assoc,add_assoc,← WithBot.coe_add,← WithBot.coe_add]
      congr 2
      push_cast
      ring

/-- The crossing is the same event for the thinned word, at the value less the loss. -/
theorem thin_crossed (hl : Level k p q) (hv : Thin I K v v')
    (hp : ∀ j, occupied p j → Within I v j) (x : ℝ) :
    crossed p (suffixHeight u v) x ↔ crossed q (suffixHeight u v') (x - k - K) := by
  unfold crossed
  rw [hl.cut]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  unfold paid
  by_cases hb : p.original.left j = ⊥
  · simp [hb,(hl.left.bot j).1 hb]
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.1 (mt (hl.left.bot j).2 hb)
  rw [hl.left j,← ha,thin_height hv (hp j (Or.inl hb))]
  norm_cast
  constructor <;> intro h <;> linarith

end TetrominoDeposition.Mix
