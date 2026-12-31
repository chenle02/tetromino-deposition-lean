/-
Le Chen. Where a crossing starts, that it is unique, and that it survives the exchange of a
box letter with an outer letter. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.WindowShared
public import TetrominoDeposition.Mix.BoxWord

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {p : Race} {h : Profile ℝ} {i j k m y : ℤ} {e f : Bool} {x r u b : ℝ} {K : ℕ}

/-- **start_cut.** Only a sticky launch next to the cut starts a crossing. -/
theorem start_cut : StartCut := by
  intro p h x r i e g hn hc
  have hw := (first_crossing g hn hc).win
  have hn' (l : ℤ) (hl : (x : Value) ≤ paid p.original.left (readRow (i,e) h) l) : l ≤ p.cut := by
    by_contra! hk
    exact hn ⟨l,hk,le_antisymm (g.left.2 ⟨l,rfl⟩) hl⟩
  have hcut : (send p (some i,e)).cut = nextCut (score p.original) p.cut i e := rfl
  obtain ⟨c,hj⟩ : ∃ c, c = (send p (some i,e)).cut+1 := ⟨_,rfl⟩
  rw [← hj] at hw ⊢
  rw [hcut] at hj
  change paid (Competition.spread p.original.left i e) h c = _ at hw
  have still (hv : Competition.spread p.original.left i e c = p.original.left c) (hci : c ≠ i) :
      e = true ∧ p.cut = i-1 ∧ c = i-1 := by
    have hh : readRow (i,e) h c = h c := by simp [readRow,hci]
    rw [paid,hv] at hw
    have hk := hn' c (by rw [paid,hh,hw])
    unfold nextCut at hj
    split_ifs at hj with h₁ h₂
    · omega
    · exact ⟨h₂.1,by omega,by omega⟩
    · omega
  by_cases hci : c = i
  · exfalso
    rw [hci] at hw hj
    have hh : h i + 1 ≤ readRow (i,e) h i := by cases e <;> simp [readRow]
    have hk := hn' i (by
      rw [← hw,paid_self]
      exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hh))
    unfold nextCut at hj
    split_ifs at hj <;> omega
  by_cases hm : e = true ∧ (c = i-1 ∨ c = i+1)
  swap
  · obtain ⟨h₁,h₂,h₃⟩ := still (at_other _ hci fun he => by
      have := fun hh => hm ⟨he,hh⟩
      exact not_or.mp this) hci
    exact ⟨h₁,.inr ⟨h₂,h₃⟩⟩
  obtain ⟨rfl,hm⟩ := hm
  refine ⟨rfl,?_⟩
  rcases le_total (p.original.left i) (p.original.left c) with hle|hle
  · exact .inr (still ((at_neighbor _ hm).trans (max_eq_left hle)) hci).2
  have hh : h c ≤ readRow (i,true) h i := by
    rcases hm with rfl|rfl <;> simp [readRow]
  rw [paid,at_neighbor _ hm,max_eq_right hle] at hw
  have hk := hn' i (by
    rw [← hw]
    exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hh))
  unfold nextCut at hj
  split_ifs at hj <;> omega

/-- After the first crossing no later launch is a first crossing. -/
lemma first_before (hy : 1 ≤ y) {A C D : List Launch} {i j : ℤ}
    (h₁ : FirstAt y u b A i (C ++ (some j,true) :: D))
    (h₂ : FirstAt y u b (A ++ (some i,true) :: C) j D) : False := by
  refine h₂.1 ?_
  have g := (prefix_optimal hy u b A (C ++ (some j,true) :: D) i true).step
  have hc := crossed_word C g h₁.2
  rw [List.append_assoc,List.cons_append,List.foldl_append,List.foldl_cons]
  exact hc

/-- **first_unique.** A word has at most one first crossing. -/
theorem first_unique : FirstUnique := by
  intro y u b A D A' D' i i' hy he h₁ h₂
  rcases List.append_eq_append_iff.1 he with ⟨C,rfl,hC⟩|⟨C,rfl,hC⟩
  · rcases C with _|⟨c,C⟩
    · simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq,Option.some.injEq,and_true] at hC
      exact ⟨(List.append_nil _).symm,hC.1,hC.2⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj hC
      exact (first_before hy h₁ h₂).elim
  · rcases C with _|⟨c,C⟩
    · simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq,Option.some.injEq,and_true] at hC
      exact ⟨List.append_nil _,hC.1.symm,hC.2.symm⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj hC
      exact (first_before hy h₂ h₁).elim

/-- Two launches of ordinary sites that do not see each other. -/
def Far (i : ℤ) (e : Bool) (j : ℤ) (f : Bool) : Prop :=
  (e = false ∧ f = false) ∨
    ((i+2 ≤ j ∨ j+2 ≤ i) ∧ (e = true → f = true → i+3 ≤ j ∨ j+3 ≤ i))

lemma Far.symm (h : Far i e j f) : Far j f i e := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact .inl ⟨h₂,h₁⟩
  · exact .inr ⟨h₁.symm,fun a b => (h₂ b a).symm⟩

/-- A free pair of ordinary launches is far, by the quiet pairs at both ends of the box. -/
lemma free_far (hp : FreePair m K (some i,e) (some j,f))
    (hm : Quiet m [(some i,e),(some j,f)]) (hn : Quiet (m+K) [(some i,e),(some j,f)]) :
    Far i e j f := by
  rcases hp with hp|hp
  swap
  · exact .inl hp
  have a₁ := hm (some i,e) (by simp)
  have a₂ := hm (some j,f) (by simp)
  have a₃ := hn (some i,e) (by simp)
  have a₄ := hn (some j,f) (by simp)
  simp only [ne_eq,Option.some.injEq] at a₁ a₂ a₃ a₄
  have key (i : ℤ) (e : Bool) : (boxCode m K (some i,e)).isSome = true ↔ m < i ∧ i ≤ m+K := by
    unfold boxCode
    dsimp only
    split_ifs with h <;> simp [h]
  have hp' : ¬ ((m < i ∧ i ≤ m+K) ↔ (m < j ∧ j ≤ m+K)) := fun h =>
    hp (Bool.eq_iff_iff.2 ((key i e).trans (h.trans (key j f).symm)))
  by_cases hs : e = false ∧ f = false
  · exact .inl hs
  refine .inr ?_
  cases e <;> cases f <;> simp only [Bool.false_eq_true,reduceCtorEq,false_implies,true_implies,
    not_true_eq_false,not_false_eq_true,and_true,and_self] at a₁ a₂ a₃ a₄ hs ⊢ <;> omega

lemma row_swap (hf : Far i e j f) (h : Profile ℝ) :
    readRow (i,e) (readRow (j,f) h) = readRow (j,f) (readRow (i,e) h) := by
  rcases hf with ⟨rfl,rfl⟩|⟨hd,-⟩
  · by_cases hij : i = j
    · rw [hij]
    funext k
    by_cases h₁ : k = i
    · subst k
      simp [readRow,hij]
    by_cases h₂ : k = j
    · subst k
      simp [readRow,Ne.symm hij]
    simp [readRow,h₁,h₂]
  · have a₁ : i ≠ j := by omega
    have a₂ : i-1 ≠ j := by omega
    have a₃ : i+1 ≠ j := by omega
    have b₁ : j ≠ i := by omega
    have b₂ : j-1 ≠ i := by omega
    have b₃ : j+1 ≠ i := by omega
    funext k
    by_cases h₁ : k = i
    · subst k
      simp [readRow,a₁,a₂,a₃]
    by_cases h₂ : k = j
    · subst k
      simp [readRow,b₁,b₂,b₃]
    simp [readRow,h₁,h₂]

lemma spread_swap (hf : Far i e j f) (Z : Board) :
    Competition.spread (Competition.spread Z i e) j f =
      Competition.spread (Competition.spread Z j f) i e := by
  rcases hf with ⟨rfl,rfl⟩|⟨hd,-⟩
  · by_cases hij : i = j
    · rw [hij]
    funext k
    by_cases h₁ : k = i
    · subst k
      simp [Competition.spread,hij]
    by_cases h₂ : k = j
    · subst k
      simp [Competition.spread,Ne.symm hij]
    simp [Competition.spread,h₁,h₂]
  · have hj : Competition.spread Z i e j = Z j := at_other Z (by omega) fun _ => by omega
    have hi : Competition.spread Z j f i = Z i := at_other Z (by omega) fun _ => by omega
    funext k
    by_cases h₁ : k = i
    · subst k
      rw [at_launch,hi,at_other _ (by omega) fun _ => by omega,at_launch]
    by_cases h₂ : k = j
    · subst k
      rw [at_launch,hj,at_other _ (by omega) fun _ => by omega,at_launch]
    have ex (Y : Board) (l : ℤ) (g : Bool) (hl : k ≠ l) : Competition.spread Y l g k =
        if g = true ∧ (k = l-1 ∨ k = l+1) then max (Y k) (Y l) else Y k := by
      rw [Competition.spread,ite_eq_right hl]
    rw [ex _ j f h₂,ex _ i e h₁,ex _ i e h₁,ex _ j f h₂,hi,hj]
    split_ifs
    · exact max_right_comm _ _ _
    all_goals rfl

lemma act_swap (hf : Far i e j f) (Y : Pair) : act (act Y i e) j f = act (act Y j f) i e := by
  unfold act
  simp only [spread_swap hf]

lemma cut_near (S : Board) (k i : ℤ) (e : Bool) :
    nextCut S k i e = k ∨ (e = true ∧ i = k ∧ nextCut S k i e = k+1) ∨
      (e = true ∧ i = k+1 ∧ nextCut S k i e = k-1) := by
  unfold nextCut
  split_ifs with h₁ h₂
  · exact .inr (.inl ⟨h₁.1,h₁.2.1,rfl⟩)
  · exact .inr (.inr ⟨h₂.1,h₂.2.1,rfl⟩)
  · exact .inl rfl

lemma cut_off (S : Board) (h : e = true → i ≠ k ∧ i ≠ k+1) : nextCut S k i e = k := by
  rcases cut_near S k i e with h₁|⟨h₁,h₂,-⟩|⟨h₁,h₂,-⟩
  · exact h₁
  · exact ((h h₁).1 h₂).elim
  · exact ((h h₁).2 h₂).elim

/-- The cut does not see a far launch. -/
lemma cut_blind (hf : Far i e j f) (Y : Pair) (k : ℤ) :
    nextCut (score (act Y i e)) k j f = nextCut (score Y) k j f := by
  cases f with
  | false => rw [cut_off _ (by simp),cut_off _ (by simp)]
  | true =>
    by_cases hk : j = k ∨ j = k+1
    swap
    · rw [cut_off _ fun _ => not_or.1 hk,cut_off _ fun _ => not_or.1 hk]
    rcases hf with ⟨-,h⟩|⟨h₁,h₂⟩
    · simp at h
    have same (l : ℤ) (hl : l = k ∨ l = k+1) : score (act Y i e) l = score Y l := by
      have hs (Z : Board) : Competition.spread Z i e l = Z l := at_other Z (by omega) fun he => by
        have := h₂ he rfl
        omega
      simp only [score,act,hs]
    unfold nextCut
    rw [same k (.inl rfl),same (k+1) (.inr rfl)]

/-- Far launches commute on the original boards and the cut. -/
lemma far_core (hf : Far i e j f) (p : Race) :
    (send (send p (some i,e)) (some j,f)).original =
        (send (send p (some j,f)) (some i,e)).original ∧
      (send (send p (some i,e)) (some j,f)).cut = (send (send p (some j,f)) (some i,e)).cut := by
  refine ⟨act_swap hf _,?_⟩
  change nextCut (score (act p.original i e)) (nextCut (score p.original) p.cut i e) j f =
    nextCut (score (act p.original j f)) (nextCut (score p.original) p.cut j f) i e
  rw [cut_blind hf,cut_blind hf.symm]
  generalize score p.original = S
  generalize p.cut = k
  cases e with
  | false => rw [cut_off (e:=false) S (by simp),cut_off (e:=false) S (by simp)]
  | true =>
    cases f with
    | false => rw [cut_off (e:=false) S (by simp),cut_off (e:=false) S (by simp)]
    | true =>
      rcases hf with ⟨h,-⟩|⟨-,h⟩
      · simp at h
      have hd := h rfl rfl
      by_cases hi : i = k ∨ i = k+1
      · have hj : nextCut S k j true = k := cut_off S fun _ => by omega
        rw [hj]
        refine cut_off S fun _ => ?_
        rcases cut_near S k i true with h|⟨-,_,h⟩|⟨-,_,h⟩ <;> omega
      · have hi' : nextCut S k i true = k := cut_off S fun _ => not_or.1 hi
        rw [hi']
        refine (cut_off S fun _ => ?_).symm
        rcases cut_near S k j true with h|⟨-,_,h⟩|⟨-,_,h⟩ <;> omega

/-- **core_swap.** A free exchange keeps the original boards and the cut. -/
theorem core_swap : CoreSwap := by
  intro m K a b hp hm hn p
  obtain ⟨_|i,e⟩ := a
  · obtain ⟨_|j,f⟩ := b <;> exact ⟨rfl,rfl⟩
  obtain ⟨_|j,f⟩ := b
  · exact ⟨rfl,rfl⟩
  exact far_core (free_far hp hm hn) p

/-- Two launches that may be exchanged: a vacancy launch, or two far launches. -/
def Loose (a c : Launch) : Prop :=
  ∀ i j, a.1 = some i → c.1 = some j → Far i a.2 j c.2

lemma free_loose {a c : Launch} (hp : FreePair m K a c) (hm : Quiet m [a,c])
    (hn : Quiet (m+K) [a,c]) : Loose a c := by
  obtain ⟨a,e⟩ := a
  obtain ⟨c,f⟩ := c
  rintro i j rfl rfl
  exact free_far hp hm hn

lemma height_swap {a c : Launch} (hl : Loose a c) (W : List Launch) :
    suffixHeight u (a :: c :: W) = suffixHeight u (c :: a :: W) := by
  obtain ⟨_|i,e⟩ := a
  · rfl
  obtain ⟨_|j,f⟩ := c
  · rfl
  exact row_swap (hl i j rfl rfl) (suffixHeight u W)

lemma height_front {W W' : List Launch} (hW : suffixHeight u W = suffixHeight u W')
    (A : List Launch) : suffixHeight u (A ++ W) = suffixHeight u (A ++ W') := by
  induction A with
  | nil => exact hW
  | cons z A ih =>
    obtain ⟨_|i,e⟩ := z
    · exact ih
    · exact congrArg (readRow (i,e)) ih

lemma crossed_core {p q : Race} (h₁ : p.original = q.original) (h₂ : p.cut = q.cut) :
    crossed p h x ↔ crossed q h x := by
  unfold crossed
  rw [h₁,h₂]

/-- The race before the crossing launch enters only through its boards and its cut, and the later
letters only through their heights. -/
lemma first_core {A A' D D' : List Launch}
    (h₁ : (A.foldl send (runPair y u b)).original = (A'.foldl send (runPair y u b)).original)
    (h₂ : (A.foldl send (runPair y u b)).cut = (A'.foldl send (runPair y u b)).cut)
    (hD : suffixHeight u D = suffixHeight u D')
    (hW : suffixHeight u (A ++ (some i,true) :: D) = suffixHeight u (A' ++ (some i,true) :: D'))
    (hf : FirstAt y u b A i D) :
    FirstAt y u b A' i D' ∧ crossSite y u b A' i = crossSite y u b A i := by
  have hs := core_send h₁ h₂ (some i,true)
  unfold FirstAt at hf ⊢
  dsimp only at hf ⊢
  rw [← hW,← hD]
  refine ⟨⟨fun h => hf.1 ((crossed_core h₁ h₂).2 h),(crossed_core hs.1 hs.2).1 hf.2⟩,?_⟩
  exact congrArg (· + 1) hs.2.symm

/-- The crossing launch moves behind the next letter. -/
lemma first_right (hy : 1 ≤ y) {A D : List Launch} {c : Launch} (hl : Loose (some i,true) c)
    (hf : FirstAt y u b A i (c :: D)) :
    FirstAt y u b (A ++ [c]) i D ∧ crossSite y u b (A ++ [c]) i = crossSite y u b A i := by
  obtain ⟨_|j,f⟩ := c
  · refine first_core (A:=A) (D:=(none,f) :: D) ?_ ?_ rfl ?_ hf
    · rw [List.foldl_append]
      rfl
    · rw [List.foldl_append]
      rfl
    · rw [List.append_assoc]
      exact height_front (W:=(some i,true) :: (none,f) :: D)
        (W':=(none,f) :: (some i,true) :: D) rfl A
  have far : Far i true j f := hl i j rfl rfl
  have hW : suffixHeight u ((A ++ [(some j,f)]) ++ (some i,true) :: D) =
      suffixHeight u (A ++ (some i,true) :: (some j,f) :: D) := by
    rw [List.append_assoc]
    exact height_front (height_swap (a:=(some j,f)) (c:=(some i,true)) (fun _ _ h₁ h₂ => by
      obtain rfl := Option.some.inj h₁
      obtain rfl := Option.some.inj h₂
      exact far.symm) D) A
  have g := prefix_optimal hy u b A ((some j,f) :: D) i true
  unfold FirstAt at hf ⊢
  unfold crossSite
  rw [hW,List.foldl_append,List.foldl_cons,List.foldl_nil]
  dsimp only at hf g ⊢
  generalize suffixHeight u (A ++ (some i,true) :: (some j,f) :: D) = H at hf g ⊢
  generalize A.foldl send (runPair y u b) = p at hf g ⊢
  obtain ⟨hn,hc⟩ := hf
  obtain ⟨-,hs⟩ := start_cut _ _ _ _ _ _ g hn hc
  have core := far_core far p
  have row : readRow (i,true) (suffixHeight u ((some j,f) :: D)) =
      readRow (j,f) (readRow (i,true) (suffixHeight u D)) := row_swap far (suffixHeight u D)
  refine ⟨⟨fun hx => ?_,?_⟩,?_⟩
  · rw [row] at g hn
    obtain ⟨rfl,hj⟩ := start_cut _ _ _ _ _ _ g hn hx
    rcases far with ⟨h,-⟩|⟨-,h⟩
    · simp at h
    have := h rfl rfl
    omega
  · rw [← crossed_core core.1 core.2]
    exact crossed_word [(some j,f)] (v:=D) g.step hc
  · rw [← core.2]
    have : (send (send p (some i,true)) (some j,f)).cut = (send p (some i,true)).cut := by
      refine cut_off (e:=f) _ fun hf => ?_
      subst f
      rcases far with ⟨h,-⟩|⟨-,h⟩
      · simp at h
      have := h rfl rfl
      omega
    rw [this]

/-- The crossing launch moves in front of the letter before it. -/
lemma first_left (hy : 1 ≤ y) {A D : List Launch} {c : Launch} (hl : Loose c (some i,true))
    (hf : FirstAt y u b (A ++ [c]) i D) :
    FirstAt y u b A i (c :: D) ∧ crossSite y u b A i = crossSite y u b (A ++ [c]) i := by
  obtain ⟨_|j,f⟩ := c
  · refine first_core (A:=A ++ [(none,f)]) (D:=D) ?_ ?_ rfl ?_ hf
    · rw [List.foldl_append]
      rfl
    · rw [List.foldl_append]
      rfl
    · rw [List.append_assoc]
      exact height_front (W:=(none,f) :: (some i,true) :: D)
        (W':=(some i,true) :: (none,f) :: D) rfl A
  have far : Far j f i true := hl j i rfl rfl
  have hW : suffixHeight u ((A ++ [(some j,f)]) ++ (some i,true) :: D) =
      suffixHeight u (A ++ (some i,true) :: (some j,f) :: D) := by
    rw [List.append_assoc]
    exact height_front (height_swap hl D) A
  have g := prefix_optimal hy u b (A ++ [(some j,f)]) D i true
  have g₀ := prefix_optimal hy u b A ((some j,f) :: D) i true
  unfold FirstAt at hf ⊢
  unfold crossSite
  rw [hW,List.foldl_append,List.foldl_cons,List.foldl_nil] at hf g
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
  dsimp only at hf g g₀ ⊢
  generalize suffixHeight u (A ++ (some i,true) :: (some j,f) :: D) = H at hf g g₀ ⊢
  generalize A.foldl send (runPair y u b) = p at hf g g₀ ⊢
  obtain ⟨hn,hc⟩ := hf
  obtain ⟨-,hs⟩ := start_cut _ _ _ _ _ _ g hn hc
  have core := far_core far p
  have row : readRow (i,true) (suffixHeight u ((some j,f) :: D)) =
      readRow (j,f) (readRow (i,true) (suffixHeight u D)) := row_swap far.symm (suffixHeight u D)
  have e₁ : (send p (some j,f)).cut = nextCut (score p.original) p.cut j f := rfl
  have e₂ : (send p (some i,true)).cut = nextCut (score p.original) p.cut i true := rfl
  have near₁ := cut_near (score p.original) p.cut j f
  have near₂ := cut_near (score p.original) p.cut i true
  rw [← e₁] at near₁
  rw [← e₂] at near₂
  have hd : f = true → j+3 ≤ i ∨ i+3 ≤ j := fun hf => by
    rcases far with ⟨-,h⟩|⟨-,h⟩
    · simp at h
    exact h hf rfl
  refine ⟨⟨fun hx => hn ?_,?_⟩,?_⟩
  · rw [row] at g₀ hx
    exact crossed_word [(some j,f)] (v:=(some i,true) :: D) g₀ hx
  · by_contra hx
    rw [crossed_core core.1 core.2] at hc
    obtain ⟨rfl,hj⟩ := start_cut _ _ _ _ _ _ g₀.step hx hc
    have := hd rfl
    omega
  · rw [core.2]
    have : (send (send p (some i,true)) (some j,f)).cut = (send p (some i,true)).cut := by
      refine cut_off (e:=f) _ fun hf => ?_
      have := hd hf
      omega
    rw [this]

/-- Two stays in a row commute in the shape. -/
lemma shape_stay_swap {ι : Type*} [DecidableEq ι] (X Y : List (ι × Bool)) (i j : ι) :
    shape (X ++ (i,false) :: (j,false) :: Y) = shape (X ++ (j,false) :: (i,false) :: Y) := by
  induction X with
  | nil => simp only [List.nil_append,shape,add_left_comm]
  | cons z X ih =>
    obtain ⟨z,_|_⟩ := z <;> simp only [List.cons_append,shape,ih]

lemma part_swap {a c : Launch} (hp : FreePair m K a c) (A D : List Launch) :
    shape (boxPart m K (A ++ a :: c :: D)) = shape (boxPart m K (A ++ c :: a :: D)) := by
  have mark (z : Launch) (l : Label (K+1)) (h : boxCode m K z = some l) : l.2 = z.2 := by
    rw [← decode_code h]
    rfl
  simp only [boxPart_append]
  rcases ha : boxCode m K a with _|⟨i,e⟩
  · simp [boxPart,List.filterMap_cons,ha]
  rcases hc : boxCode m K c with _|⟨j,f⟩
  · simp [boxPart,List.filterMap_cons,hc]
  rcases hp with hp|⟨h₁,h₂⟩
  · simp [ha,hc] at hp
  obtain rfl : e = false := (mark a _ ha).trans h₁
  obtain rfl : f = false := (mark c _ hc).trans h₂
  have := shape_stay_swap (boxPart m K A) (boxPart m K D) i j
  simpa [boxPart,List.filterMap_cons,ha,hc] using this

/-- An outer letter next to a sticky inner one. -/
lemma outer_of_sticky {a c : Launch} (hp : FreePair m K a c) (hs : a.2 = true ∨ c.2 = true)
    (hi : (boxCode m K a).isSome) : boxCode m K c = none := by
  rcases hp with hp|⟨h₁,h₂⟩
  · rw [hi] at hp
    exact Option.not_isSome_iff_eq_none.1 fun h => hp h.symm
  · rw [h₁,h₂] at hs
    simp at hs

/-- **cross_swap.** A free exchange keeps the heights, the first crossing and its site. -/
theorem cross_swap : CrossSwap := by
  rintro m K _ _ ⟨A,a,c,D,hp,rfl,rfl⟩ hm hn y u b U R hy -
  have sub (n : ℤ) (h : Quiet n (A ++ a :: c :: D)) : Quiet n [a,c] := fun z hz => h z (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> simp)
  have hl : Loose a c := free_loose hp (sub _ hm) (sub _ hn)
  have pair (E : List Launch) : suffixHeight u (a :: c :: E) = suffixHeight u (c :: a :: E) :=
    height_swap hl E
  refine ⟨fun j => ?_,?_⟩
  · simp only [List.append_assoc,List.cons_append]
    exact congrFun (height_front (height_front (pair _).symm A) U) j
  rintro A₀ i ⟨D₀,hV,hf⟩
  rcases List.append_eq_append_iff.1 hV with ⟨C,rfl,hC⟩|⟨C,rfl,hC⟩
  · rcases C with _|⟨z,_|⟨z',C⟩⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj hC
      rw [List.append_nil] at hf ⊢
      obtain ⟨h₁,h₂⟩ := first_right hy hl hf
      rw [List.append_assoc] at h₁ h₂
      refine ⟨A ++ [c],⟨D,by simp,h₁⟩,h₂,fun hi => ?_⟩
      rw [boxPart_append]
      simp [boxPart,outer_of_sticky hp (.inl rfl) hi]
    · obtain ⟨rfl,hC'⟩ := List.cons.inj hC
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show c :: D = (some i,true) :: D₀ from hC')
      rw [← List.append_assoc] at hf
      obtain ⟨h₁,h₂⟩ := first_left hy hl hf
      refine ⟨A,⟨a :: D,rfl,h₁⟩,by rw [h₂,List.append_assoc],fun hi => ?_⟩
      rw [boxPart_append]
      have : boxCode m K a = none := by
        refine outer_of_sticky (a:=(some i,true)) (c:=a) ?_ (.inl rfl) hi
        exact hp.imp Ne.symm And.symm
      simp [boxPart,this]
    · obtain ⟨rfl,hC'⟩ := List.cons.inj hC
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show c :: D = z' :: (C ++ (some i,true) :: D₀) from hC')
      have core := core_swap m K a c hp (sub _ hm) (sub _ hn)
        ((U ++ A).foldl send (runPair y u b))
      have full := core_word core.1 core.2 C
      have fold (a c : Launch) : (U ++ (A ++ a :: c :: C)).foldl send (runPair y u b) =
          C.foldl send (send (send ((U ++ A).foldl send (runPair y u b)) a) c) := by
        rw [← List.append_assoc,List.foldl_append]
        rfl
      obtain ⟨h₁,h₂⟩ := first_core (A':=U ++ (A ++ c :: a :: C)) (D':=D₀ ++ R)
        (by rw [fold,fold]; exact full.1) (by rw [fold,fold]; exact full.2) rfl
        (by
          simp only [List.append_assoc,List.cons_append]
          exact height_front (height_front (pair _) A) U) hf
      exact ⟨A ++ c :: a :: C,⟨D₀,by simp,h₁⟩,h₂,fun _ => (part_swap hp A C).symm⟩
  · rcases C with _|⟨z,C⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj hC
      rw [List.append_nil] at hV ⊢
      obtain ⟨h₁,h₂⟩ := first_right hy hl hf
      rw [List.append_assoc] at h₁ h₂
      refine ⟨A₀ ++ [c],⟨D,by simp,h₁⟩,h₂,fun hi => ?_⟩
      rw [boxPart_append]
      simp [boxPart,outer_of_sticky hp (.inl rfl) hi]
    · obtain ⟨rfl,hC'⟩ := List.cons.inj hC
      obtain rfl : D₀ = C ++ a :: c :: D := hC'
      obtain ⟨h₁,h₂⟩ := first_core (A':=U ++ A₀) (D':=C ++ c :: a :: D ++ R) rfl rfl
        (by
          simp only [List.append_assoc,List.cons_append]
          exact height_front (pair _) C)
        (by
          simp only [List.append_assoc,List.cons_append]
          exact height_front (height_front (height_front (pair _) ((some i,true) :: C)) A₀) U) hf
      exact ⟨A₀,⟨C ++ c :: a :: D,by simp,h₁⟩,h₂,fun _ => rfl⟩

end TetrominoDeposition.Mix
