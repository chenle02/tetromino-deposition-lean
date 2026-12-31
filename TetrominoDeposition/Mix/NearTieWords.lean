/-
Le Chen. Steps 2 and 3 of L:mix-n-g02 on finite words. The best path of
the source that loses at the price takes the colour of the other source at one launch. The
vacancy then holds the value of that path, and every extra launch that the path does not match
is a gain. No bound on the distance from the tie is used. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Cell.PrefixPrice
public import TetrominoDeposition.Cell.IncrementHole

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Cell Cell.Competition

namespace NearTie

variable {p : Race} {h : Profile ℝ} {i j k y : ℤ} {e d : Bool} {x r ρ γ u : ℝ}
  {w v : List Launch}

/-- The total ρ is large enough to fix the colour: more than the best of the source 0 for the
right colour, at least the best of the other source for the left one. -/
def ahead (d : Bool) (x r ρ : ℝ) : Prop := if d then x < ρ else r ≤ ρ

lemma image_of_ahead (g : Optimal p h x r) (hρ : ahead d x r ρ)
    (hj : (ρ : Value) ≤ paid (chooseBoard d p.original) h j) :
    imageSite p.cut j = j + lane d := by
  cases d with
  | false =>
    have hρ : r ≤ ρ := hρ
    have hs : j ≤ p.cut := by
      by_contra hc
      have hl : p.original.left j ≠ ⊥ := by
        intro he
        have hj : (ρ : Value) ≤ p.original.left j + (h j : Value) := hj
        rw [he, WithBot.bot_add] at hj
        exact WithBot.coe_ne_bot (le_bot_iff.mp hj)
      have ht := (WithBot.add_lt_add_iff_right (by simp : (h j : Value) ≠ ⊥)).mpr
        ((g.order.2 j (not_le.mp hc)).1.resolve_left hl)
      have h3 := (hj.trans_lt ht).trans_le (g.right.2 ⟨j,rfl⟩)
      exact absurd (WithBot.coe_lt_coe.mp h3) (not_lt.mpr hρ)
    simp [imageSite, hs, lane]
  | true =>
    have hρ : x < ρ := hρ
    have hs : ¬ j ≤ p.cut := by
      intro hc
      have h3 := (hj.trans (add_le_add (g.order.1 j hc).1 (le_refl (h j : Value)))).trans
        (g.left.2 ⟨j,rfl⟩)
      exact absurd (WithBot.coe_le_coe.mp h3) (not_le.mpr hρ)
    simp [imageSite, hs, lane]

/-- Some site carries the total ρ in the colour d, and its image carries γ. -/
def Follows (d : Bool) (p : Race) (h : Profile ℝ) (ρ γ : ℝ) : Prop :=
  ∃ j, (ρ : Value) ≤ paid (chooseBoard d p.original) h j ∧
    (γ : Value) ≤ score p.enlarged (j + lane d) + (h j : Value)

lemma follows_word (w : List Launch) (hρ : ahead d x r ρ)
    (g : Optimal p (suffixHeight u w) x r) (hc : Follows d p (suffixHeight u w) ρ γ) :
    Follows d (w.foldl send p) (fun j => u*(j:ℝ)) ρ γ := by
  induction w generalizing p with
  | nil => exact hc
  | cons z w ih =>
    rcases z with ⟨_|i,e⟩
    · refine ih (g.extra e) ?_
      obtain ⟨j,h1,h2⟩ := hc
      refine ⟨j,h1,h2.trans (add_le_add ?_ le_rfl)⟩
      change _ ≤ score (act p.enlarged _ _) _
      rw [score_act]
      exact spread_floor _ _ _ _
    · change Optimal p (readRow (i,e) (suffixHeight u w)) x r at g
      refine ih g.step ?_
      obtain ⟨j,h1,h2⟩ := hc
      obtain ⟨l,hl,he⟩ := walk_both (chooseBoard d p.original) (score p.enlarged)
        i (imageSite p.cut i) j (lane d) e (suffixHeight u w)
        (fun e => e ▸ image_of_ahead g hρ h1)
      refine ⟨l,?_,?_⟩
      · change _ ≤ paid (chooseBoard d (act p.original i e)) _ l
        rw [chosen_act]
        exact h1.trans hl
      · change _ ≤ score (act p.enlarged (imageSite p.cut i) e) _ + _
        rw [score_act]
        exact h2.trans he

/-- The path rests at the site next to the vacancy on the side of its colour. -/
structure Rests (d : Bool) (k : ℤ) (p : Race) (h : Profile ℝ) (x r ρ γ : ℝ) : Prop where
  cut : p.cut = k
  valid : Optimal p h x r
  win : (ρ : Value) ≤ paid (chooseBoard d p.original) h (k + lane d)
  gap : (γ : Value) ≤ score p.enlarged (k+1) + (h (k + lane d) : Value)

/-- Extra launches less the launches of one site. -/
def excess (s : ℤ) (w : List Launch) : ℝ :=
  (w.map fun z => if z.1 = none then (1:ℝ) else if z.1 = some s then -1 else 0).sum

lemma excess_cons (s : ℤ) (z : Launch) (w : List Launch) : excess s (z::w) =
    (if z.1 = none then (1:ℝ) else if z.1 = some s then -1 else 0) + excess s w := by
  simp [excess]

/-- No sticky launch next to the vacancy. -/
def calm (k : ℤ) (w : List Launch) : Prop :=
  ∀ z ∈ w, z.2 = true → z.1 ≠ some k ∧ z.1 ≠ some (k+1)

lemma Rests.idle (ht : Rests d k p (suffixHeight u (w++v)) x r ρ γ) (hw : calm k w) :
    Rests d k (w.foldl send p) (suffixHeight u v) x r ρ (γ + excess (k + lane d) w) := by
  induction w generalizing p γ with
  | nil => simpa [excess] using ht
  | cons z w ih =>
    have hz := hw z List.mem_cons_self
    have hw' : calm k w := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    rw [excess_cons, ← add_assoc]
    refine ih ?_ hw'
    rcases z with ⟨_|i,e⟩
    · refine ⟨ht.cut,ht.valid.extra e,ht.win,?_⟩
      change _ ≤ score (act p.enlarged (p.cut+1) e) (k+1) + _
      rw [score_act, ht.cut, at_launch, ite_eq_left rfl, WithBot.coe_add, WithBot.coe_one,
        add_right_comm]
      exact add_le_add ht.gap le_rfl
    · have hq : Optimal p (readRow (i,e) (suffixHeight u (w++v))) x r := ht.valid
      have h1 : (ρ : Value) ≤ paid (chooseBoard d p.original)
        (readRow (i,e) (suffixHeight u (w++v))) (k + lane d) := ht.win
      have h2 : (γ : Value) ≤ score p.enlarged (k+1) +
        ((readRow (i,e) (suffixHeight u (w++v)) (k + lane d) : ℝ) : Value) := ht.gap
      have hn : e = true → i ≠ k ∧ i ≠ k+1 := fun he =>
        ⟨fun h => (hz he).1 (congrArg some h),fun h => (hz he).2 (congrArg some h)⟩
      refine ⟨?_,hq.step,?_,?_⟩
      · change nextCut (score p.original) p.cut i e = k
        rw [ht.cut, nextCut, ite_eq_right (fun h => (hn h.1).1 h.2.1),
          ite_eq_right (fun h => (hn h.1).2 h.2.1)]
      · change _ ≤ paid (chooseBoard d (act p.original i e)) _ _
        rw [chosen_act]
        by_cases hi : k + lane d = i
        · rw [hi] at h1 ⊢
          have he : e = false := by
            by_contra he
            have := hn (by simpa using he)
            cases d <;> simp [lane] at hi <;> omega
          subst he
          rw [paid_self]
          simpa [paid, readRow] using h1
        · rw [paid, readRow, ite_eq_right hi] at h1
          exact h1.trans (add_le_add (spread_floor _ _ _ _) le_rfl)
      · change _ ≤ score (act p.enlarged (imageSite p.cut i) e) (k+1) + _
        rw [score_act]
        refine le_trans ?_ (add_le_add (spread_floor _ _ _ _) le_rfl)
        by_cases hi : k + lane d = i
        · have he : e = false := by
            by_contra he
            have := hn (by simpa using he)
            cases d <;> simp [lane] at hi <;> omega
          subst he
          have e1 : readRow (i,false) (suffixHeight u (w++v)) (k + lane d) =
              suffixHeight u (w++v) (k + lane d) + 1 := by simp [readRow, hi]
          rw [e1] at h2
          rw [ite_eq_right (by simp), ite_eq_left (by simp [hi])]
          have h3 := add_le_add h2 (le_refl ((-1:ℝ) : Value))
          rw [← WithBot.coe_add] at h3
          refine h3.trans (le_of_eq ?_)
          rw [add_assoc, ← WithBot.coe_add]
          congr 2
          ring
        · rw [readRow, ite_eq_right hi] at h2
          rw [ite_eq_right (by simp), ite_eq_right (by simpa using fun h => hi h.symm), add_zero]
          exact h2

lemma Rests.jump (ht : Rests d k p h x r ρ γ) : Follows d (send p (none,true)) h ρ γ := by
  refine ⟨k + lane d,ht.win,ht.gap.trans (add_le_add ?_ le_rfl)⟩
  change _ ≤ score (act p.enlarged (p.cut+1) true) (k + lane d + lane d)
  rw [score_act, ht.cut]
  apply from_center
  cases d <;> simp [lane]

/-- The best value of the source that loses. -/
def least (d : Bool) (x r : ℝ) : ℝ := chosenValue (!d) x r

/-- A best site of the losing source has the colour of the other source. -/
def crossed (d : Bool) (Y : Pair) (k : ℤ) (h : Profile ℝ) (x r : ℝ) : Prop :=
  ∃ j, paid (chooseBoard (!d) Y) h j = (least d x r : Value) ∧ imageSite k j = j + lane d

/-- Where a best site after a launch was before it. -/
lemma before_launch {L : Board} {q : ℝ} (hL : ∀ l, paid L (readRow (i,e) h) l ≤ (q : Value))
    (hj : paid (spread L i e) h j = (q : Value)) :
    (j = i ∧ paid L (readRow (i,e) h) i = (q : Value)) ∨
    (j ≠ i ∧ paid L (readRow (i,e) h) j = (q : Value) ∧ L j + (h j : Value) = (q : Value)) ∨
    (e = true ∧ (j = i-1 ∨ j = i+1) ∧ paid L (readRow (i,e) h) i = (q : Value) ∧
      L i + (h j : Value) = (q : Value)) := by
  have hi : h i + 1 ≤ readRow (i,e) h i := by
    cases e <;> simp [readRow]
  by_cases h1 : j = i
  · subst h1
    refine .inl ⟨rfl,le_antisymm (hL _) ?_⟩
    rw [← hj, paid_self]
    exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hi)
  have stay (hs : L j + (h j : Value) = (q : Value)) :
      paid L (readRow (i,e) h) j = (q : Value) := by
    rw [paid, readRow, ite_eq_right h1]; exact hs
  by_cases h2 : e = true ∧ (j = i-1 ∨ j = i+1)
  · obtain ⟨rfl,h2⟩ := h2
    rw [paid_neighbor _ _ h2] at hj
    rcases max_choice (paid L h j) (L i + (h j : Value)) with hm|hm
    · rw [hm] at hj
      exact .inr (.inl ⟨h1,stay hj,hj⟩)
    · rw [hm] at hj
      refine .inr (.inr ⟨rfl,h2,le_antisymm (hL _) ?_,hj⟩)
      rw [← hj]
      refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
      rcases h2 with rfl|rfl <;> simp [readRow]
  · rw [paid, spread, ite_eq_right h1, ite_eq_right h2] at hj
    exact .inr (.inl ⟨h1,stay hj,hj⟩)

lemma ne_bot_of_paid {a : Value} {b q : ℝ} (hq : a + (b : Value) = (q : Value)) : a ≠ ⊥ := by
  rintro rfl
  rw [WithBot.bot_add] at hq
  exact WithBot.coe_ne_bot hq.symm

/-- Before the launch both sites at the cut are within reach of the value m, read at the site s. -/
def close (p : Race) (h : Profile ℝ) (m : ℝ) (s : ℤ) : Prop :=
  (m : Value) ≤ score p.original p.cut + (h s : Value) ∧
    (m : Value) ≤ score p.original (p.cut+1) + (h s : Value)

lemma change_right (g : Optimal p (readRow (i,e) h) x r) (he : e = true)
    (hi : (i = p.cut+1 ∧ (send p (some i,e)).cut = p.cut-1) ∨
      (i = p.cut ∧ (send p (some i,e)).cut = p.cut))
    (hx : p.original.left p.cut + (h ((send p (some i,e)).cut+1) : Value) = (x : Value))
    (hZ : score p.original p.cut < score p.original (p.cut+1)) :
    close p h x ((send p (some i,e)).cut + lane true) ∧ ∃ ρ, ahead true x r ρ ∧
      Rests true (send p (some i,e)).cut (send p (some i,e)) h x r ρ x := by
  subst he
  set l := (send p (some i,true)).cut with hl
  have a1 := g.order.1 p.cut le_rfl
  have a2 := g.order.2 (p.cut+1) (by omega)
  have hc : close p h x (l + lane true) := by
    have h1 : (x : Value) ≤ score p.original p.cut + (h (l + lane true) : Value) := by
      rw [a1.score_eq]; exact hx.ge
    exact ⟨h1,h1.trans (add_le_add hZ.le le_rfl)⟩
  rw [a1.score_eq, a2.score_eq] at hZ
  refine ⟨hc,?_⟩
  have w1 : p.original.right (p.cut+1) ≤ spread p.original.right i true (l+1) := by
    rcases hi with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1]; exact from_center _ (by omega)
    · rw [h2]; exact spread_floor _ _ _ _
  have w2 : p.original.left p.cut ≤
      spread (score p.enlarged) (imageSite p.cut i) true (l+1) := by
    refine (a1.2.trans (le_max_left _ (p.enlarged.right p.cut))).trans ?_
    change score p.enlarged p.cut ≤ _
    rcases hi with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h2, sub_add_cancel]; exact spread_floor _ _ _ _
    · rw [h1, h2, show imageSite p.cut p.cut = p.cut by simp [imageSite]]
      exact from_center _ (by omega)
  have hlt : (x : Value) < spread p.original.right i true (l+1) + (h (l+1) : Value) := by
    rw [← hx]
    exact (WithBot.add_lt_add_iff_right (by simp)).mpr (hZ.trans_le w1)
  obtain ⟨ρ,hρ⟩ := WithBot.ne_bot_iff_exists.mp (bot_le.trans_lt hlt).ne'
  refine ⟨ρ,WithBot.coe_lt_coe.mp (hρ ▸ hlt),rfl,g.step,hρ.le,?_⟩
  change (x : Value) ≤ score (act p.enlarged (imageSite p.cut i) true) (l+1) + (h (l+1) : Value)
  rw [score_act, ← hx]
  exact add_le_add w2 le_rfl

lemma change_left (g : Optimal p (readRow (i,e) h) x r) (he : e = true)
    (hi : (i = p.cut ∧ (send p (some i,e)).cut = p.cut+1) ∨
      (i = p.cut+1 ∧ (send p (some i,e)).cut = p.cut))
    (hx : p.original.right (p.cut+1) + (h (send p (some i,e)).cut : Value) = (r : Value))
    (hZ : score p.original (p.cut+1) ≤ score p.original p.cut) :
    close p h r ((send p (some i,e)).cut + lane false) ∧ ∃ ρ, ahead false x r ρ ∧
      Rests false (send p (some i,e)).cut (send p (some i,e)) h x r ρ r := by
  subst he
  set l := (send p (some i,true)).cut with hl
  have a1 := g.order.1 p.cut le_rfl
  have a2 := g.order.2 (p.cut+1) (by omega)
  have hc : close p h r (l + lane false) := by
    have h1 : (r : Value) ≤ score p.original (p.cut+1) + (h (l + lane false) : Value) := by
      rw [a2.score_eq, show lane false = 0 from rfl, add_zero]; exact hx.ge
    exact ⟨h1.trans (add_le_add hZ le_rfl),h1⟩
  rw [a1.score_eq, a2.score_eq] at hZ
  refine ⟨hc,?_⟩
  have w1 : p.original.left p.cut ≤ spread p.original.left i true l := by
    rcases hi with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1]; exact from_center _ (by omega)
    · rw [h2]; exact spread_floor _ _ _ _
  have w2 : p.original.right (p.cut+1) ≤
      spread (score p.enlarged) (imageSite p.cut i) true (l+1) := by
    refine (a2.2.trans (le_max_right (p.enlarged.left (p.cut+1+1)) _)).trans ?_
    change score p.enlarged (p.cut+1+1) ≤ _
    rcases hi with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h2]; exact spread_floor _ _ _ _
    · rw [h1, h2, show imageSite p.cut (p.cut+1) = p.cut+1+1 by simp [imageSite]]
      exact from_center _ (by omega)
  refine ⟨r,le_refl r,rfl,g.step,?_,?_⟩
  · change (r : Value) ≤ spread p.original.left i true (l+0) + (h (l+0) : Value)
    rw [add_zero, ← hx]
    exact add_le_add (hZ.trans w1) le_rfl
  · change (r : Value) ≤ score (act p.enlarged (imageSite p.cut i) true) (l+1) +
      (h (l+0) : Value)
    rw [score_act, add_zero, ← hx]
    exact add_le_add w2 le_rfl

/-- Step 2 of the book: the launch at which the best path of the losing source changes colour. -/
theorem change_rests (g : Optimal p (readRow (i,e) h) x r) (hd : if d then x < r else r ≤ x)
    (h0 : ¬ crossed d p.original p.cut (readRow (i,e) h) x r)
    (h1 : crossed d (send p (some i,e)).original (send p (some i,e)).cut h x r) :
    e = true ∧ (i = p.cut ∨ i = p.cut + 1) ∧
      ((send p (some i,e)).cut + lane d = p.cut ∨ (send p (some i,e)).cut + lane d = p.cut + 1) ∧
      close p h (least d x r) ((send p (some i,e)).cut + lane d) ∧ ∃ ρ, ahead d x r ρ ∧
      Rests d (send p (some i,e)).cut (send p (some i,e)) h x r ρ (least d x r) := by
  obtain ⟨j,hj,hc⟩ := h1
  change paid (chooseBoard (!d) (act p.original i e)) h j = _ at hj
  rw [chosen_act] at hj
  have hb := before_launch (fun l => (g.chosen (!d)).2 ⟨l,rfl⟩) hj
  have no (l : ℤ) (hl : paid (chooseBoard (!d) p.original) (readRow (i,e) h) l =
      (least d x r : Value)) : imageSite p.cut l ≠ l + lane d := fun hh => h0 ⟨l,hl,hh⟩
  have hcut : (send p (some i,e)).cut = nextCut (score p.original) p.cut i e := rfl
  cases d with
  | true =>
    have hc : (send p (some i,e)).cut < j := by
      by_contra hn
      simp [imageSite, not_lt.mp hn, lane] at hc
    have no' (l : ℤ) (hl : paid p.original.left (readRow (i,e) h) l = (x : Value)) :
        l ≤ p.cut := by
      by_contra hn
      exact no l hl (by simp [imageSite, hn, lane])
    have hd : x < r := hd
    have fin (hx : p.original.left p.cut + (h j : Value) = (x : Value)) (he : e = true)
        (hi : (i = p.cut+1 ∧ (send p (some i,e)).cut = p.cut-1) ∨
          (i = p.cut ∧ (send p (some i,e)).cut = p.cut))
        (h3 : j = (send p (some i,e)).cut+1)
        (hZ : score p.original p.cut < score p.original (p.cut+1)) :=
      (⟨he,hi.elim (fun h => .inr h.1) (fun h => .inl h.1),
        hi.elim (fun h => .inl (by rw [h.2]; simp [lane]))
          (fun h => .inr (by rw [h.2]; simp [lane])),
        change_right g he hi (h3 ▸ hx) hZ⟩ : e = true ∧ (i = p.cut ∨ i = p.cut + 1) ∧
          ((send p (some i,e)).cut + lane true = p.cut ∨
            (send p (some i,e)).cut + lane true = p.cut + 1) ∧
          close p h x ((send p (some i,e)).cut + lane true) ∧ ∃ ρ, ahead true x r ρ ∧
            Rests true (send p (some i,e)).cut (send p (some i,e)) h x r ρ x)
    rcases hb with ⟨rfl,h2⟩|⟨h1,h2,h3⟩|⟨he,h1,h2,h3⟩
    · have := no' _ h2
      rw [hcut, nextCut] at hc
      split_ifs at hc <;> omega
    · have h4 := no' _ h2
      by_cases hA : e = true ∧ i = p.cut+1 ∧
        score p.original p.cut < score p.original (p.cut+1)
      · have hv : (send p (some i,e)).cut = p.cut-1 := by
          rw [hcut, nextCut, ite_eq_right (fun h => by omega), ite_eq_left hA]
        obtain rfl : j = p.cut := by omega
        exact fin h3 hA.1 (.inl ⟨hA.2.1,hv⟩) (by omega) hA.2.2
      · rw [hcut, nextCut, ite_eq_right hA] at hc
        split_ifs at hc <;> omega
    · have h4 := no' _ h2
      have h5 : ¬ (e = true ∧ i = p.cut+1 ∧
          score p.original p.cut < score p.original (p.cut+1)) := fun h => by omega
      by_cases hA : e = true ∧ i = p.cut ∧ score p.original p.cut ≠ ⊥ ∧
        score p.original (p.cut+1) ≤ score p.original p.cut
      · rw [hcut, nextCut, ite_eq_left hA] at hc
        omega
      · have hv : (send p (some i,e)).cut = p.cut := by
          rw [hcut, nextCut, ite_eq_right hA, ite_eq_right h5]
        obtain rfl : i = p.cut := by omega
        have hbot : score p.original p.cut ≠ ⊥ := by
          rw [(g.order.1 p.cut le_rfl).score_eq]
          exact ne_bot_of_paid h3
        exact fin h3 he (.inr ⟨rfl,hv⟩) (by omega)
          (not_le.mp fun h => hA ⟨he,rfl,hbot,h⟩)
  | false =>
    have hc : j ≤ (send p (some i,e)).cut := by
      by_contra hn
      simp [imageSite, hn, lane] at hc
    have no' (l : ℤ) (hl : paid p.original.right (readRow (i,e) h) l = (r : Value)) :
        p.cut < l := by
      by_contra hn
      exact no l hl (by simp [imageSite, not_lt.mp hn, lane])
    have fin (hx : p.original.right (p.cut+1) + (h j : Value) = (r : Value)) (he : e = true)
        (hi : (i = p.cut ∧ (send p (some i,e)).cut = p.cut+1) ∨
          (i = p.cut+1 ∧ (send p (some i,e)).cut = p.cut))
        (h3 : j = (send p (some i,e)).cut)
        (hZ : score p.original (p.cut+1) ≤ score p.original p.cut) :=
      (⟨he,hi.elim (fun h => .inl h.1) (fun h => .inr h.1),
        hi.elim (fun h => .inr (by rw [h.2]; simp [lane]))
          (fun h => .inl (by rw [h.2]; simp [lane])),
        change_left g he hi (h3 ▸ hx) hZ⟩ : e = true ∧ (i = p.cut ∨ i = p.cut + 1) ∧
          ((send p (some i,e)).cut + lane false = p.cut ∨
            (send p (some i,e)).cut + lane false = p.cut + 1) ∧
          close p h r ((send p (some i,e)).cut + lane false) ∧ ∃ ρ, ahead false x r ρ ∧
            Rests false (send p (some i,e)).cut (send p (some i,e)) h x r ρ r)
    rcases hb with ⟨rfl,h2⟩|⟨h1,h2,h3⟩|⟨he,h1,h2,h3⟩
    · have := no' _ h2
      rw [hcut, nextCut] at hc
      split_ifs at hc <;> omega
    · have h4 := no' _ h2
      by_cases hA : e = true ∧ i = p.cut ∧ score p.original p.cut ≠ ⊥ ∧
        score p.original (p.cut+1) ≤ score p.original p.cut
      · have hv : (send p (some i,e)).cut = p.cut+1 := by
          rw [hcut, nextCut, ite_eq_left hA]
        obtain rfl : j = p.cut+1 := by omega
        exact fin h3 hA.1 (.inl ⟨hA.2.1,hv⟩) hv.symm hA.2.2.2
      · rw [hcut, nextCut, ite_eq_right hA] at hc
        split_ifs at hc <;> omega
    · have h4 := no' _ h2
      have h5 : ¬ (e = true ∧ i = p.cut ∧ score p.original p.cut ≠ ⊥ ∧
          score p.original (p.cut+1) ≤ score p.original p.cut) := fun h => by omega
      by_cases hA : e = true ∧ i = p.cut+1 ∧
        score p.original p.cut < score p.original (p.cut+1)
      · rw [hcut, nextCut, ite_eq_right h5, ite_eq_left hA] at hc
        omega
      · have hv : (send p (some i,e)).cut = p.cut := by
          rw [hcut, nextCut, ite_eq_right h5, ite_eq_right hA]
        obtain rfl : i = p.cut+1 := by omega
        exact fin h3 he (.inr ⟨rfl,hv⟩) (by omega) (not_lt.mp fun h => hA ⟨he,rfl,h⟩)

/-- Step 3 of the book on one word. The path of the losing source changes colour at the launch
(i,e). In the launches v₁ after it no sticky one is next to the vacancy; then a sticky extra comes.
The enlarged word beats the losing source by the extra launches of v₁ less those of the site. -/
theorem word_gain (hy : 1 ≤ y) (b : ℝ) (w v₁ v₂ : List Launch) :
    let W := w ++ (some i,e) :: (v₁ ++ (none,true) :: v₂)
    let v := v₁ ++ (none,true) :: v₂
    let p := w.foldl send (runPair y 0 b)
    let q := send p (some i,e)
    let x := suffixHeight 0 W 0
    let r := suffixHeight 0 W y + b
    (if d then x < r else r ≤ x) →
    ¬ crossed d p.original p.cut (readRow (i,e) (suffixHeight 0 v)) x r →
    crossed d q.original q.cut (suffixHeight 0 v) x r →
    calm q.cut v₁ →
    least d x r + excess (q.cut + lane d) v₁ ≤ priced (y+1) 0 b (lineWord (runPair y 0 b) W) := by
  intro W v p q x r hd h0 h1 hc
  have g : Optimal p (readRow (i,e) (suffixHeight 0 v)) x r := by
    have := prefix_optimal hy 0 b w v i e
    simpa only [zero_mul, sub_zero] using this
  obtain ⟨-,-,-,-,ρ,hρ,hr⟩ := change_rests g hd h0 h1
  have h2 := hr.idle hc
  have h3 := follows_word v₂ hρ (h2.valid.extra true) h2.jump
  obtain ⟨j,-,h4⟩ := h3
  have e1 : v₂.foldl send (send (v₁.foldl send q) (none,true)) =
      W.foldl send (runPair y 0 b) := by
    simp only [W, List.foldl_append, List.foldl_cons]
    rfl
  rw [e1, line_enlarged] at h4
  have hg := price_account (y+1) 0 b 0 (b-0*y) (lineWord (runPair y 0 b) W)
    (by push_cast; ring)
  refine WithBot.coe_le_coe.mp ((h4.trans (le_of_eq ?_)).trans (hg.2 ⟨j + lane d,rfl⟩))
  have e2 : (fun l : ℤ => (0:ℝ) * l) j = 0 := zero_mul _
  have e3 : (0:ℝ) * ((j + lane d : ℤ) : ℝ) = 0 := zero_mul _
  rw [e2, score, account, sub_zero, e3]
  exact (max_add_add_right (α := WithBot ℝ) _ _ _).symm

end NearTie

end TetrominoDeposition.Mix
