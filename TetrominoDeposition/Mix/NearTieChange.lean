/-
Le Chen. Steps 2 and 3 of L:mix-n-g02: the change of colour of a word of
ordinary launches. It is the first launch after which a best site of the losing source has the
other colour, so it is unique, and it exists once both searches can share a site. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearTieWords
public import TetrominoDeposition.Cell.CommonTurnClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Cell Cell.Competition

namespace NearTie

open scoped Classical

variable {y : ℤ} {b : ℝ} {A A' D D' : List Letter} {z z' : Letter}

/-- The flat scores that a word gives to all outputs. -/
def flat (W : List Letter) : Profile ℝ := W.foldr readRow (fun j => 0*(j:ℝ))

/-- The source 0 loses at the price b. -/
def loses (y : ℤ) (b : ℝ) (W : List Letter) : Bool := decide (flat W 0 < flat W y + b)

/-- After the launches A, with D still to come, a best site of the losing source has the colour
of the other source. -/
def crossedAt (y : ℤ) (b : ℝ) (A D : List Letter) : Prop :=
  crossed (loses y b (A ++ D)) (ordinaryRun y b A).original (ordinaryRun y b A).cut (flat D)
    (flat (A ++ D) 0) (flat (A ++ D) y + b)

/-- The launch z is the first after which this holds. -/
def changes (y : ℤ) (b : ℝ) (A : List Letter) (z : Letter) (D : List Letter) : Prop :=
  (∀ A' D', A' ++ D' = A ++ z::D → A'.length ≤ A.length → ¬ crossedAt y b A' D') ∧
    crossedAt y b (A ++ [z]) D

lemma changes.unique (h : changes y b A z D) (h' : changes y b A' z' D')
    (e : A ++ z::D = A' ++ z'::D') : A = A' ∧ z = z' ∧ D = D' := by
  have le {A A' D D' : List Letter} {z z' : Letter} (h : changes y b A z D)
      (h' : changes y b A' z' D') (e : A ++ z::D = A' ++ z'::D') : A'.length ≤ A.length := by
    by_contra hn
    refine h'.1 (A ++ [z]) D (by rw [← e]; simp) ?_ h.2
    rw [List.length_append, List.length_singleton]
    omega
  obtain ⟨e1,e2⟩ := List.append_inj e (le_antisymm (le h' h e.symm) (le h h' e))
  exact ⟨e1,(List.cons.inj e2).1,(List.cons.inj e2).2⟩

lemma start_uncrossed (hy : 1 ≤ y) (D : List Letter) : ¬ crossedAt y b [] D := by
  rintro ⟨j,h1,h2⟩
  have hc : (ordinaryRun y b []).cut = 0 := rfl
  rw [hc] at h2
  have hb : chooseBoard (!loses y b ([] ++ D)) (ordinaryRun y b []).original j ≠ ⊥ :=
    ne_bot_of_paid h1
  cases hl : loses y b ([] ++ D) with
  | true =>
    rw [hl] at hb h2
    have : j = 0 := by
      by_contra hj
      exact hb (ite_eq_right hj)
    subst this
    simp [imageSite, lane] at h2
  | false =>
    rw [hl] at hb h2
    have : j = y := by
      by_contra hj
      exact hb (ite_eq_right hj)
    subst this
    simp [imageSite, lane] at h2
    omega

theorem change_exists (hy : 1 ≤ y) (h : crossedAt y b A D) :
    ∃ C z E, A = C ++ z::E ∧ changes y b C z (E ++ D) := by
  have hex : ∃ n, crossedAt y b (A.take n) (A.drop n ++ D) :=
    ⟨A.length,by simpa using h⟩
  let n := Nat.find hex
  have hn : crossedAt y b (A.take n) (A.drop n ++ D) := Nat.find_spec hex
  have hmin (k : ℕ) (hk : k < n) : ¬ crossedAt y b (A.take k) (A.drop k ++ D) :=
    Nat.find_min hex hk
  have hle : n ≤ A.length := Nat.find_min' hex (by simpa using h)
  have h0 : n ≠ 0 := by
    intro h0
    rw [h0] at hn
    exact start_uncrossed hy _ hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hlt : k < A.length := by omega
  have e1 : A = A.take k ++ A[k] :: A.drop (k+1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  refine ⟨A.take k,A[k],A.drop (k+1),e1,?_,?_⟩
  · intro A' D' e hl hc
    have e2 : A' ++ D' = A ++ D := by
      rw [e, ← List.cons_append, ← List.append_assoc, ← e1]
    have hl' : A'.length ≤ k := by
      rw [List.length_take] at hl; omega
    have e3 : A' = A.take A'.length := by
      have := congrArg (List.take A'.length) e2
      rwa [List.take_left, List.take_append_of_le_length (by omega)] at this
    have e4 : D' = A.drop A'.length ++ D := by
      have := congrArg (List.drop A'.length) e2
      rwa [List.drop_left, List.drop_append_of_le_length (by omega)] at this
    refine hmin A'.length (by omega) ?_
    rw [← e3, ← e4]
    exact hc
  · have : A.take k ++ [A[k]] = A.take n := by
      rw [hk]; exact List.take_append_getElem hlt
    rw [this, ← Nat.succ_eq_add_one, ← hk]
    exact hn

lemma run_original (y : ℤ) (b : ℝ) (A : List Letter) :
    (ordinaryRun y b A).original = applyPair (start y b) A := by
  have := line_projection (liftWord A) (beginRace y b)
  rwa [lift_keep] at this

/-- A common best site is a crossing, at every price. -/
theorem crossed_of_together (hy : 1 ≤ y) (h : together y 0 A D) : crossedAt y b A D := by
  obtain ⟨j,h1,h2⟩ := (common_split y 0 b A D).mpr h
  rw [← run_original] at h1 h2
  change _ = ((flat (A ++ D) 0 : ℝ) : Value) at h1
  change _ = ((flat (A ++ D) y + b : ℝ) : Value) at h2
  have ho : Aligned (ordinaryRun y b A).original (ordinaryRun y b A).enlarged
      (ordinaryRun y b A).cut := aligned_fold (liftWord A) _ (aligned_start y hy b)
  refine ⟨j,?_,?_⟩
  · cases hl : loses y b (A ++ D)
    · exact h2
    · exact h1
  · cases hl : loses y b (A ++ D) with
    | true =>
      have hlt : flat (A ++ D) 0 < flat (A ++ D) y + b := of_decide_eq_true hl
      have : ¬ j ≤ (ordinaryRun y b A).cut := by
        intro hj
        have h3 := add_le_add (ho.1 j hj).1 (le_refl ((flat D j : ℝ) : Value))
        exact absurd (WithBot.coe_le_coe.mp ((h2.symm.trans_le h3).trans_eq h1)) (not_le.mpr hlt)
      simp [imageSite, this, lane]
    | false =>
      have hle : flat (A ++ D) y + b ≤ flat (A ++ D) 0 := not_lt.mp (of_decide_eq_false hl)
      have : j ≤ (ordinaryRun y b A).cut := by
        by_contra hj
        have h3 := (WithBot.add_lt_add_iff_right (by simp : ((flat D j : ℝ) : Value) ≠ ⊥)).mpr
          ((ho.2 j (not_le.mp hj)).1.resolve_left (ne_bot_of_paid h1))
        exact absurd (WithBot.coe_lt_coe.mp ((h1.symm.trans_lt h3).trans_eq h2)) (not_lt.mpr hle)
      simp [imageSite, this, lane]

/-- The last site of the source 0 just after the change. -/
def newCut (y : ℤ) (b : ℝ) (A : List Letter) (z : Letter) : ℤ := (ordinaryRun y b (A ++ [z])).cut

/-- The site where the path of the losing source rests after the change. -/
def restSite (y : ℤ) (b : ℝ) (A : List Letter) (z : Letter) (D : List Letter) : ℤ :=
  newCut y b A z + lane (loses y b (A ++ z::D))

/-- The ordinary state of a word that also has extra launches. -/
lemma race_state (y : ℤ) (b : ℝ) (w : List Launch) :
    (w.foldl send (runPair y 0 b)).original = (ordinaryRun y b (keepOrdinary w)).original ∧
      (w.foldl send (runPair y 0 b)).cut = (ordinaryRun y b (keepOrdinary w)).cut := by
  have e : runPair y 0 b = beginRace y b := by rw [runPair, zero_mul, sub_zero]
  rw [e]
  exact ⟨by rw [line_projection, run_original]; rfl,cut_agrees y b w⟩

lemma keep_middle (w v : List Launch) (z : Letter) :
    keepOrdinary (w ++ (some z.1,z.2) :: v) = keepOrdinary w ++ z :: keepOrdinary v := by
  simp [keepOrdinary, List.filterMap_append]

/-- The change of the ordinary word, read on a word that also has extra launches. -/
lemma changes.word {w v : List Launch} (h : changes y b (keepOrdinary w) z (keepOrdinary v)) :
    let O := keepOrdinary (w ++ (some z.1,z.2) :: v)
    let p := w.foldl send (runPair y 0 b)
    let q := send p (some z.1,z.2)
    (if loses y b O then flat O 0 < flat O y + b else flat O y + b ≤ flat O 0) ∧
    ¬ crossed (loses y b O) p.original p.cut (readRow z (suffixHeight 0 v))
        (flat O 0) (flat O y + b) ∧
      crossed (loses y b O) q.original q.cut (suffixHeight 0 v) (flat O 0) (flat O y + b) ∧
      q.cut = newCut y b (keepOrdinary w) z := by
  intro O p q
  have eO : O = keepOrdinary w ++ z :: keepOrdinary v := keep_middle w v z
  have e1 : keepOrdinary (w ++ [(some z.1,z.2)]) = keepOrdinary w ++ [z] := keep_middle w [] z
  have eq : q = (w ++ [(some z.1,z.2)]).foldl send (runPair y 0 b) := by
    rw [List.foldl_append]; rfl
  have hq := race_state y b (w ++ [(some z.1,z.2)])
  rw [← eq, e1] at hq
  have hp := race_state y b w
  refine ⟨?_,?_,?_,hq.2⟩
  · by_cases hl : flat O 0 < flat O y + b
    · rw [ite_eq_left (by simpa [loses] using hl)]; exact hl
    · rw [ite_eq_right (by simpa [loses] using hl)]; exact not_lt.mp hl
  · intro hc
    refine h.1 _ (z :: keepOrdinary v) rfl le_rfl ?_
    rw [hp.1, hp.2, eO] at hc
    exact hc
  · have h2 := h.2
    rw [crossedAt, List.append_assoc, List.singleton_append] at h2
    rw [hq.1, hq.2, eO]
    exact h2

lemma optimal_word (hy : 1 ≤ y) (b : ℝ) (w v : List Launch) (z : Letter) :
    let O := keepOrdinary (w ++ (some z.1,z.2) :: v)
    Optimal (w.foldl send (runPair y 0 b)) (readRow z (suffixHeight 0 v))
      (flat O 0) (flat O y + b) := by
  have := prefix_optimal hy 0 b w v z.1 z.2
  simp only [zero_mul, sub_zero] at this
  exact this

/-- The change is an E launch within distance two of its cut. -/
theorem changes.contact (hy : 1 ≤ y) (h : changes y b A z D) : z.2 = true ∧
    |z.1 - newCut y b A z| ≤ 2 := by
  have h' : changes y b (keepOrdinary (liftWord A)) z (keepOrdinary (liftWord D)) := by
    rwa [lift_keep, lift_keep]
  obtain ⟨h1,h2,h3,h4⟩ := h'.word
  obtain ⟨he,hi,-⟩ := change_rests (optimal_word hy b _ _ z) h1 h2 h3
  rw [lift_keep] at h4
  refine ⟨he,?_⟩
  rw [← h4]
  have hr := cut_range (score ((liftWord A).foldl send (runPair y 0 b)).original)
    ((liftWord A).foldl send (runPair y 0 b)).cut z.1 z.2
  change |z.1 - nextCut (score ((liftWord A).foldl send (runPair y 0 b)).original)
    ((liftWord A).foldl send (runPair y 0 b)).cut z.1 z.2| ≤ 2
  rw [abs_le]
  omega

/-- The last site of the source 0 just before the change, in backward time. -/
def oldCut (y : ℤ) (b : ℝ) (A : List Letter) : ℤ := (ordinaryRun y b A).cut

/-- The change and the resting site are at the old cut or next to it on the right. -/
theorem changes.near (hy : 1 ≤ y) (h : changes y b A z D) :
    (z.1 = oldCut y b A ∨ z.1 = oldCut y b A + 1) ∧
      (restSite y b A z D = oldCut y b A ∨ restSite y b A z D = oldCut y b A + 1) ∧
      |newCut y b A z - oldCut y b A| ≤ 1 := by
  have h' : changes y b (keepOrdinary (liftWord A)) z (keepOrdinary (liftWord D)) := by
    rwa [lift_keep, lift_keep]
  obtain ⟨h1,h2,h3,h4⟩ := h'.word
  obtain ⟨-,hi,hr,-,-⟩ := change_rests (optimal_word hy b _ _ z) h1 h2 h3
  have h5 := (race_state y b (liftWord A)).2
  rw [lift_keep] at h4 h5
  have eO : keepOrdinary (liftWord A ++ (some z.1,z.2) :: liftWord D) = A ++ z :: D := by
    rw [keep_middle, lift_keep, lift_keep]
  have hc := cut_range (score ((liftWord A).foldl send (runPair y 0 b)).original)
    ((liftWord A).foldl send (runPair y 0 b)).cut z.1 z.2
  change _ ≤ (send ((liftWord A).foldl send (runPair y 0 b)) (some z.1,z.2)).cut ∧
    (send ((liftWord A).foldl send (runPair y 0 b)) (some z.1,z.2)).cut ≤ _ at hc
  rw [h4, eO, h5] at hr
  rw [h5] at hi
  rw [h4, h5] at hc
  refine ⟨hi,hr,?_⟩
  unfold oldCut
  rw [abs_le]
  omega

/-- Both sites at the old cut are within h and the step of the later profile of the best. -/
def closeWord (y : ℤ) (b h : ℝ) (A D : List Letter) : Prop :=
  let k := oldCut y b A
  let J := score (ordinaryRun y b A).original
  let m := max (flat (A ++ D) 0) (flat (A ++ D) y + b) - (h + |flat D k - flat D (k+1)|)
  (m : Value) ≤ J k + (flat D k : Value) ∧ (m : Value) ≤ J (k+1) + (flat D (k+1) : Value)

/-- Without the launch of the change, both sites at the cut are near winners. -/
theorem changes.dropped (hy : 1 ≤ y) (h : changes y b A z D) {g : ℝ}
    (hg : |flat (A ++ z :: D) 0 - (flat (A ++ z :: D) y + b)| ≤ g) : closeWord y b g A D := by
  have h' : changes y b (keepOrdinary (liftWord A)) z (keepOrdinary (liftWord D)) := by
    rwa [lift_keep, lift_keep]
  obtain ⟨h1,h2,h3,h4⟩ := h'.word
  obtain ⟨-,-,hr,hc,-⟩ := change_rests (optimal_word hy b _ _ z) h1 h2 h3
  obtain ⟨e0,e5⟩ := race_state y b (liftWord A)
  have eO : keepOrdinary (liftWord A ++ (some z.1,z.2) :: liftWord D) = A ++ z :: D := by
    rw [keep_middle, lift_keep, lift_keep]
  have eD : suffixHeight 0 (liftWord D) = flat D := by rw [suffixHeight, lift_keep]; rfl
  rw [lift_keep] at e0 e5
  rw [eO, e5] at hr
  rw [close, eO, e0, e5, eD] at hc
  set s := (send ((liftWord A).foldl send (runPair y 0 b)) (some z.1,z.2)).cut +
    lane (loses y b (A ++ z :: D))
  have hmono (j : ℤ) : flat (A ++ D) j ≤ flat (A ++ z :: D) j :=
    subword_row (List.Sublist.append (List.Sublist.refl A) (List.sublist_cons_self z D))
      (fun j => 0*(j:ℝ)) j
  have hl : max (flat (A ++ D) 0) (flat (A ++ D) y + b) - g ≤
      least (loses y b (A ++ z :: D)) (flat (A ++ z :: D) 0) (flat (A ++ z :: D) y + b) := by
    have m0 := hmono 0
    have m1 := hmono y
    obtain ⟨g1,g2⟩ := abs_le.mp hg
    have hM : max (flat (A ++ D) 0) (flat (A ++ D) y + b) ≤
        max (flat (A ++ z :: D) 0) (flat (A ++ z :: D) y + b) :=
      max_le_max m0 (by linarith)
    cases hd : loses y b (A ++ z :: D)
    · change _ ≤ flat (A ++ z :: D) y + b
      have : max (flat (A ++ z :: D) 0) (flat (A ++ z :: D) y + b) ≤
        flat (A ++ z :: D) y + b + g := max_le (by linarith) (by linarith)
      linarith
    · change _ ≤ flat (A ++ z :: D) 0
      have : max (flat (A ++ z :: D) 0) (flat (A ++ z :: D) y + b) ≤
        flat (A ++ z :: D) 0 + g := max_le (by linarith) (by linarith)
      linarith
  have st (k : ℤ) {v : Value} (hs : |flat D s - flat D k| ≤
        |flat D (oldCut y b A) - flat D (oldCut y b A + 1)|)
      (hv : ((least (loses y b (A ++ z :: D)) (flat (A ++ z :: D) 0)
        (flat (A ++ z :: D) y + b) : ℝ) : Value) ≤ v + (flat D s : Value)) :
      ((max (flat (A ++ D) 0) (flat (A ++ D) y + b) -
        (g + |flat D (oldCut y b A) - flat D (oldCut y b A + 1)|) : ℝ) : Value) ≤
          v + (flat D k : Value) := by
    induction v using WithBot.recBotCoe with
    | bot =>
      rw [WithBot.bot_add] at hv
      exact absurd (le_bot_iff.mp hv) WithBot.coe_ne_bot
    | coe v =>
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at hv ⊢
      have := (abs_le.mp hs).2
      linarith
  have hr : s = oldCut y b A ∨ s = oldCut y b A + 1 := hr
  refine ⟨st _ ?_ hc.1,st _ ?_ hc.2⟩
  · rcases hr with e|e <;> rw [e]
    · simp
    · rw [abs_sub_comm]
  · rcases hr with e|e <;> rw [e]
    simp

/-- The gain at the change, for any extra launches put into the word. -/
theorem changes.gain (hy : 1 ≤ y) {w v₁ v₂ : List Launch}
    (h : changes y b (keepOrdinary w) z (keepOrdinary (v₁ ++ (none,true) :: v₂)))
    (hc : calm (newCut y b (keepOrdinary w) z) v₁) :
    let W := w ++ (some z.1,z.2) :: (v₁ ++ (none,true) :: v₂)
    let O := keepOrdinary W
    excess (restSite y b (keepOrdinary w) z (keepOrdinary (v₁ ++ (none,true) :: v₂))) v₁ -
        |flat O 0 - (flat O y + b)| ≤
      priced (y+1) 0 b (lineWord (runPair y 0 b) W) - priced y 0 b O := by
  intro W O
  obtain ⟨h1,h2,h3,h4⟩ := h.word
  have h5 := word_gain (i := z.1) (e := z.2) (d := loses y b O) hy b w v₁ v₂ h1 h2 h3
    (h4 ▸ hc)
  rw [h4] at h5
  have eO : O = keepOrdinary w ++ z :: keepOrdinary (v₁ ++ (none,true) :: v₂) :=
    keep_middle _ _ z
  rw [restSite, ← eO]
  have e6 : priced y 0 b O = max (flat O 0) (flat O y + b) := by
    change max (flat O 0) (flat O y - 0*(y:ℝ) + b) = _
    rw [zero_mul, sub_zero]
  have e7 : max (flat O 0) (flat O y + b) - |flat O 0 - (flat O y + b)| ≤
      least (loses y b O) (flat O 0) (flat O y + b) := by
    by_cases hl : flat O 0 < flat O y + b
    · have : loses y b O = true := by simpa [loses] using hl
      rw [this, max_eq_right hl.le, abs_of_neg (sub_neg.mpr hl)]
      change _ ≤ flat O 0
      linarith
    · have : loses y b O = false := by simpa [loses] using hl
      rw [this, max_eq_left (not_lt.mp hl), abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hl))]
      change _ ≤ flat O y + b
      linarith
  rw [e6]
  have h6 := e7.trans (le_sub_iff_add_le.mpr h5)
  linarith

end NearTie

end TetrominoDeposition.Mix
