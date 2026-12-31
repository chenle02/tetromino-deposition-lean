/-
Le Chen. The first time an optimal path of the left source stands where the right source is
ahead, for a price gap of any size, and the gain of many stays at the vacancy. Book, Chapter
14 (L:power-price).
-/
module

public import TetrominoDeposition.Cell.PrefixPrice

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {p : Race} {h : Profile ℝ} {i j k y : ℤ} {e : Bool} {x r s u b : ℝ}
  {v w A : List Launch}

/-- Some optimal path of the left source stands to the right of the cut. -/
def crossed (p : Race) (h : Profile ℝ) (x : ℝ) : Prop :=
  ∃ j, p.cut < j ∧ paid p.original.left h j = (x : Value)

/-- A decision at j moves to one site t, the same for all boards and all shifts. -/
lemma walk_all (i j : ℤ) (e : Bool) (h : Profile ℝ) :
    ∃ t, ∀ (W : Board) (i' c : ℤ), (j = i → i' = i+c) →
      W (j+c) + (readRow (i,e) h j : Value) ≤ spread W i' e (t+c) + (h t : Value) := by
  by_cases hi : j = i
  swap
  · refine ⟨j,fun W i' c _ => ?_⟩
    simp only [readRow,ite_eq_right hi]
    exact add_le_add (spread_floor _ _ _ _) le_rfl
  subst j
  have stay (he : readRow (i,e) h i = h i+1) (W : Board) (c : ℤ) :
      W (i+c) + (readRow (i,e) h i : Value) ≤ spread W (i+c) e (i+c) + (h i : Value) := by
    rw [he,at_launch,add_assoc,add_comm (1:Value),WithBot.coe_add,WithBot.coe_one]
  cases e with
  | false => exact ⟨i,fun W i' c hc => hc rfl ▸ stay (by simp [readRow]) W c⟩
  | true =>
    have step (l : ℤ) (hl : l = i-1 ∨ l = i+1) (he : readRow (i,true) h i = h l)
        (W : Board) (c : ℤ) :
        W (i+c) + (readRow (i,true) h i : Value) ≤
          spread W (i+c) true (l+c) + (h l : Value) := by
      rw [he]
      exact add_le_add (from_center W (by omega)) le_rfl
    have ht : readRow (i,true) h i = max (h i+1) (max (h (i-1)) (h (i+1))) := by
      simp [readRow]
    rcases max_choice (h i+1) (max (h (i-1)) (h (i+1))) with he|he
    · exact ⟨i,fun W i' c hc => hc rfl ▸ stay (ht.trans he) W c⟩
    rcases max_choice (h (i-1)) (h (i+1)) with hl|hl
    · exact ⟨i-1,fun W i' c hc => hc rfl ▸ step _ (Or.inl rfl) (ht.trans (he.trans hl)) W c⟩
    · exact ⟨i+1,fun W i' c hc => hc rfl ▸ step _ (Or.inr rfl) (ht.trans (he.trans hl)) W c⟩

lemma right_ahead (g : Aligned p.original p.enlarged p.cut) (hj : p.cut < j)
    (hx : paid p.original.left h j = (x : Value)) : p.original.left j < p.original.right j := by
  refine (g.2 j hj).1.resolve_left fun he => ?_
  simp [paid,he] at hx

/-- An optimal path past the cut, with a score s for its copy one site to the right. -/
def Follows (p : Race) (h : Profile ℝ) (x s : ℝ) : Prop :=
  ∃ j, p.cut < j ∧ paid p.original.left h j = (x : Value) ∧
    (s : Value) ≤ p.enlarged.left (j+1) + (h j : Value)

lemma Follows.extra (g : Follows p h x s) (e : Bool) : Follows (send p (none,e)) h x s := by
  obtain ⟨j,hj,hx,hs⟩ := g
  exact ⟨j,hj,hx,hs.trans (add_le_add (spread_floor _ _ _ _) le_rfl)⟩

lemma cross_step (g : Optimal p (readRow (i,e) h) x r) (hj : p.cut < j)
    (hx : paid p.original.left (readRow (i,e) h) j = (x : Value)) :
    ∃ t, (send p (some i,e)).cut < t ∧
      paid (send p (some i,e)).original.left h t = (x : Value) ∧
      p.enlarged.left (j+1) + (readRow (i,e) h j : Value) ≤
        (send p (some i,e)).enlarged.left (t+1) + (h t : Value) := by
  obtain ⟨t,ht⟩ := walk_all i j e h
  have hl := ht p.original.left i 0 (fun _ => (add_zero i).symm)
  have hr := ht p.original.right i 0 (fun _ => (add_zero i).symm)
  have hv := ht p.enlarged.left (imageSite p.cut i) 1 fun hi => by
    rw [imageSite,ite_eq_right (by omega)]
  simp only [add_zero] at hl hr
  have g' := g.step
  have hx' : paid (send p (some i,e)).original.left h t = (x : Value) :=
    le_antisymm (g'.left.2 ⟨t,rfl⟩) (hx.symm.trans_le hl)
  refine ⟨t,?_,hx',hv⟩
  by_contra! hc
  have h₁ := (g'.order.1 t hc).1
  have h₂ : (x : Value) < p.original.right j + (readRow (i,e) h j : Value) := by
    rw [← hx]
    exact (WithBot.add_lt_add_iff_right (by simp)).mpr (right_ahead g.order hj hx)
  exact absurd (h₂.trans_le (hr.trans ((add_le_add h₁ le_rfl).trans_eq hx'))) (lt_irrefl _)

lemma Follows.step (g : Optimal p (readRow (i,e) h) x r) (hf : Follows p (readRow (i,e) h) x s) :
    Follows (send p (some i,e)) h x s := by
  obtain ⟨j,hj,hx,hs⟩ := hf
  obtain ⟨t,ht,hx',hv⟩ := cross_step g hj hx
  exact ⟨t,ht,hx',hs.trans hv⟩

lemma Follows.word (w : List Launch) (g : Optimal p (suffixHeight u w) x r)
    (hf : Follows p (suffixHeight u w) x s) :
    Follows (w.foldl send p) (fun j => u*(j:ℝ)) x s := by
  induction w generalizing p with
  | nil => exact hf
  | cons z w ih =>
    rcases z with ⟨_|i,e⟩
    · exact ih (g.extra e) (hf.extra e)
    · change Optimal p (readRow (i,e) (suffixHeight u w)) x r at g
      exact ih g.step (Follows.step g hf)

/-- A crossing lasts, so there is at most one launch at which it begins. -/
lemma crossed_word (w : List Launch) (g : Optimal p (suffixHeight u (w ++ v)) x r)
    (hc : crossed p (suffixHeight u (w ++ v)) x) :
    crossed (w.foldl send p) (suffixHeight u v) x := by
  induction w generalizing p with
  | nil => exact hc
  | cons z w ih =>
    rcases z with ⟨_|i,e⟩
    · exact ih (g.extra e) hc
    · change Optimal p (readRow (i,e) (suffixHeight u (w ++ v))) x r at g
      obtain ⟨j,hj,hx⟩ := hc
      obtain ⟨t,ht,hx',_⟩ := cross_step g hj hx
      exact ih g.step ⟨t,ht,hx'⟩

/-- An optimal path waits just right of the cut. The left source has the score s when it
takes the vacancy there instead. -/
structure Waits (k : ℤ) (p : Race) (h : Profile ℝ) (x r s : ℝ) : Prop where
  cut : p.cut = k
  valid : Optimal p h x r
  win : paid p.original.left h (k+1) = (x : Value)
  gap : (s : Value) ≤ p.enlarged.left (k+1) + (h (k+1) : Value)

/-- At the first crossing the left source reaches the vacancy with its full score. -/
theorem first_crossing (g : Optimal p (readRow (i,e) h) x r)
    (hn : ¬ crossed p (readRow (i,e) h) x) (hc : crossed (send p (some i,e)) h x) :
    Waits (send p (some i,e)).cut (send p (some i,e)) h x r x := by
  obtain ⟨j,hj,hx⟩ := hc
  have hn' (l : ℤ) (hl : (x : Value) ≤ paid p.original.left (readRow (i,e) h) l) : l ≤ p.cut := by
    by_contra! hk
    exact hn ⟨l,hk,le_antisymm (g.left.2 ⟨l,rfl⟩) hl⟩
  have hcut : (send p (some i,e)).cut = nextCut (score p.original) p.cut i e := rfl
  have hsite : j = (send p (some i,e)).cut + 1 ∧
      (x : Value) ≤ (send p (some i,e)).enlarged.left j + (h j : Value) := by
    rw [hcut] at hj ⊢
    change paid (spread p.original.left i e) h j = _ at hx
    change _ ∧ _ ≤ spread p.enlarged.left (imageSite p.cut i) e j + _
    have still (hv : spread p.original.left i e j = p.original.left j) (hji : j ≠ i) :
        j = nextCut (score p.original) p.cut i e + 1 ∧
          (x : Value) ≤ spread p.enlarged.left (imageSite p.cut i) e j + (h j : Value) := by
      have hh : readRow (i,e) h j = h j := by simp [readRow,hji]
      rw [paid,hv] at hx
      have hk := hn' j (by rw [paid,hh,hx])
      refine ⟨?_,?_⟩
      · unfold nextCut at hj ⊢
        split_ifs at hj ⊢ <;> omega
      · rw [← hx]
        exact add_le_add ((g.order.1 j hk).2.trans (spread_floor _ _ _ _)) le_rfl
    by_cases hji : j = i
    · subst j
      have hh : h i + 1 ≤ readRow (i,e) h i := by
        cases e <;> simp [readRow]
      have hk := hn' i (by
        rw [← hx,paid_self]
        exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hh))
      unfold nextCut at hj
      split_ifs at hj <;> omega
    by_cases hm : e = true ∧ (j = i-1 ∨ j = i+1)
    swap
    · exact still (at_other _ hji fun he => by
        have := fun hh => hm ⟨he,hh⟩
        exact not_or.mp this) hji
    obtain ⟨rfl,hm⟩ := hm
    rcases le_total (p.original.left i) (p.original.left j) with hle|hle
    · exact still ((at_neighbor _ hm).trans (max_eq_left hle)) hji
    have hh : h j ≤ readRow (i,true) h i := by
      rcases hm with rfl|rfl <;> simp [readRow]
    rw [paid,at_neighbor _ hm,max_eq_right hle] at hx
    have hk := hn' i (by
      rw [← hx]
      exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hh))
    have hik : i = p.cut ∧ j = p.cut+1 ∧ nextCut (score p.original) p.cut i true = p.cut := by
      unfold nextCut at hj ⊢
      split_ifs at hj ⊢ <;> omega
    refine ⟨by omega,?_⟩
    rw [imageSite,ite_eq_left hk,← hx]
    exact add_le_add ((g.order.1 i hk).2.trans (from_center _ hm)) le_rfl
  obtain ⟨rfl,hs⟩ := hsite
  exact ⟨rfl,g.step,hx,hs⟩

/-- A stay on the path takes one from the lead of the vacancy, any other stay nothing. -/
lemma Waits.stay (ht : Waits k p (readRow (i,false) h) x r s) :
    Waits k (send p (some i,false)) h x r (if i = k+1 then s-1 else s) := by
  have hc : (send p (some i,false)).cut = k := by
    change nextCut (score p.original) p.cut i false = k
    simp [nextCut,ht.cut]
  have hv : p.enlarged.left (k+1) ≤ (send p (some i,false)).enlarged.left (k+1) :=
    spread_floor p.enlarged.left _ _ _
  by_cases hi : i = k+1
  · subst i
    have hr : readRow (k+1,false) h (k+1) = h (k+1) + 1 := by simp [readRow]
    refine ⟨hc,ht.valid.step,?_,?_⟩
    · change paid (spread p.original.left (k+1) false) h (k+1) = _
      rw [paid_self p.original.left,← hr]
      exact ht.win
    · have hg := ht.gap
      rw [hr] at hg
      rw [ite_eq_left rfl]
      have h₁ : ((s:ℝ):Value) + ((-1:ℝ):Value) ≤
          p.enlarged.left (k+1) + ((h (k+1)+1:ℝ):Value) + ((-1:ℝ):Value) :=
        add_le_add hg le_rfl
      rw [add_assoc,← WithBot.coe_add,← WithBot.coe_add] at h₁
      rw [show s + -1 = s-1 by ring,show h (k+1)+1+ -1 = h (k+1) by ring] at h₁
      exact h₁.trans (add_le_add hv le_rfl)
  · have hr : readRow (i,false) h (k+1) = h (k+1) := by simp [readRow,Ne.symm hi]
    refine ⟨hc,ht.valid.step,?_,?_⟩
    · have hw := ht.win
      rw [paid,hr] at hw
      change paid (spread p.original.left i false) h (k+1) = _
      rw [paid,at_other p.original.left (Ne.symm hi) (by simp)]
      exact hw
    · have hg := ht.gap
      rw [hr] at hg
      rw [ite_eq_right hi]
      exact hg.trans (add_le_add hv le_rfl)

lemma Waits.extra (ht : Waits k p h x r s) (e : Bool) :
    Waits k (send p (none,e)) h x r (s+1) := by
  refine ⟨ht.cut,ht.valid.extra e,ht.win,?_⟩
  change _ ≤ spread p.enlarged.left (p.cut+1) e (k+1) + _
  rw [ht.cut,at_launch,WithBot.coe_add,WithBot.coe_one,add_right_comm]
  exact add_le_add ht.gap le_rfl

lemma Waits.jump (ht : Waits k p h x r s) : Follows (send p (none,true)) h x s := by
  refine ⟨k+1,?_,ht.win,?_⟩
  · change p.cut < k+1
    rw [ht.cut]
    omega
  · refine ht.gap.trans (add_le_add ?_ le_rfl)
    change _ ≤ spread p.enlarged.left (p.cut+1) true (k+1+1)
    rw [ht.cut]
    exact from_center _ (Or.inr rfl)

/-- Stays at the vacancy less stays at the site z of the path. -/
def lead (z : ℤ) (A : List Launch) : ℝ :=
  (A.countP fun a => a.1 = none) - (A.countP fun a => a.1 = some z)

lemma lead_none (z : ℤ) (e : Bool) (A : List Launch) :
    lead z ((none,e) :: A) = 1 + lead z A := by
  unfold lead
  rw [List.countP_cons_of_pos (by simp),List.countP_cons_of_neg (by simp)]
  push_cast
  ring

lemma lead_some (z i : ℤ) (e : Bool) (A : List Launch) :
    lead z ((some i,e) :: A) = lead z A - if i = z then 1 else 0 := by
  unfold lead
  rw [List.countP_cons_of_neg (by simp)]
  by_cases hi : i = z
  · rw [List.countP_cons_of_pos (by simp [hi]),ite_eq_left hi]
    push_cast
    ring
  · rw [List.countP_cons_of_neg (by simp [hi]),ite_eq_right hi]
    ring

lemma Waits.slab (A : List Launch) (hA : ∀ a ∈ A, a.2 = false)
    (ht : Waits k p (suffixHeight u (A ++ v)) x r s) :
    Waits k (A.foldl send p) (suffixHeight u v) x r (s + lead (k+1) A) := by
  induction A generalizing p s with
  | nil => simpa [lead] using ht
  | cons a A ih =>
    have he := hA a List.mem_cons_self
    have hA' := fun a ha => hA a (List.mem_cons_of_mem _ ha)
    rcases a with ⟨_|i,e⟩
    · have hh := ih hA' (Waits.extra ht e)
      rw [add_assoc,← lead_none (k+1) e A] at hh
      exact hh
    · change e = false at he
      subst e
      have hh := ih hA' (Waits.stay ht)
      have eq : (if i = k+1 then s-1 else s) + lead (k+1) A =
          s + lead (k+1) ((some i,false) :: A) := by
        rw [lead_some]
        split_ifs <;> ring
      rw [eq] at hh
      exact hh

/-- The gain at the first crossing. A slab of stays comes next, then a sticky launch at the
vacancy. The enlarged search earns the lead of the vacancy over the path in the slab. -/
theorem wide_gain (hy : 1 ≤ y) (hu : 0 ≤ u) (w A v : List Launch) (i : ℤ) (e : Bool)
    (hA : ∀ a ∈ A, a.2 = false) :
    let W := w ++ (some i,e) :: (A ++ (none,true) :: v)
    let p := w.foldl send (runPair y u b)
    let q := send p (some i,e)
    let x := suffixHeight u W 0
    ¬ crossed p (readRow (i,e) (suffixHeight u (A ++ (none,true) :: v))) x →
    crossed q (suffixHeight u (A ++ (none,true) :: v)) x →
    x + lead (q.cut+1) A ≤ priced (y+1) u b (lineWord (runPair y u b) W) := by
  intro W p q x hn hc
  have g : Optimal p (readRow (i,e) (suffixHeight u (A ++ (none,true) :: v))) x _ :=
    prefix_optimal hy u b w _ i e
  have h₁ := (first_crossing g hn hc).slab A hA
  have h₂ := Follows.word (u:=u) v (h₁.valid.extra true) h₁.jump
  have e₁ : v.foldl send (send (A.foldl send q) (none,true)) = W.foldl send (runPair y u b) := by
    unfold W
    rw [List.foldl_append,List.foldl_cons,List.foldl_append,List.foldl_cons]
  obtain ⟨j,_,_,hj⟩ := h₂
  rw [e₁,line_enlarged] at hj
  have hg := price_account (y+1) u b u (b-u*y) (lineWord (runPair y u b) W)
    (by push_cast; ring)
  refine WithBot.coe_le_coe.mp ((hj.trans ?_).trans (hg.2 ⟨j+1,rfl⟩))
  refine le_max_of_le_left (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  push_cast
  linarith

end TetrominoDeposition.Mix
