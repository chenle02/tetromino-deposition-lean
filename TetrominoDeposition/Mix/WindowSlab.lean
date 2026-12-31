/-
Le Chen. The new word of one window: its first crossing, and the outer letters mixed into its
slab. The comparison of the two races is the one of `window_profit`, here with the crossing as
its conclusion.
-/
module

public import TetrominoDeposition.Mix.BoxWord

@[expose] public section
noncomputable section

open scoped Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {p q : Race} {u b : ℝ} {y i j m : ℤ} {I : Set ℤ} {k K M : ℕ}
  {A B S U R w w' v v' X Y Z : List Launch}

/-- **window_crosses.** Under the conditions of `window_profit` the new word has its first crossing
at the same launch and with the same site. -/
theorem window_crosses (hy : 1 ≤ y) (U R A B : List Launch) (i : ℤ)
    (hA : ∀ a ∈ A, a.2 = false) (hB : ∀ a ∈ B, a.2 = false)
    (hw : Pare I k w w') (hv : Pare I K v v') (hs : Sealed I (w ++ (some i,true) :: v))
    (hK : k+K ≤ M) :
    let W := (U ++ w) ++ (some i,true) :: (v ++ R)
    let p := (U ++ w).foldl send (runPair y u b)
    let q := send p (some i,true)
    ¬ crossed p (readRow (i,true) (suffixHeight u (v ++ R))) (suffixHeight u W 0) →
    crossed q (suffixHeight u (v ++ R)) (suffixHeight u W 0) →
    q.cut+1 ∈ I →
    (∀ j ∈ I, visits j A + visits j B ≤ M) → (∀ j ∉ I, visits j A + visits j B = 0) →
    visits (q.cut+1) A + visits (q.cut+1) B = M →
    FirstAt y u b (U ++ w') i (slab A B (v' ++ R)) ∧
      crossSite y u b (U ++ w') i = crossSite y u b (U ++ w) i := by
  intro W p q hn hc hI hM hO hz
  let T := slab A B (v' ++ R)
  let W' := (U ++ w') ++ (some i,true) :: T
  let p' := (U ++ w').foldl send (runPair y u b)
  let q' := send p' (some i,true)
  let D : ℝ := M - k - K
  have hD : 0 ≤ D := by
    have : ((k+K:ℕ):ℝ) ≤ M := by exact_mod_cast hK
    push_cast at this
    unfold D
    linarith
  obtain ⟨s₁,s₂⟩ := hs i (List.mem_append_right _ List.mem_cons_self)
  have hsw := hs.left
  have hsv := hs.right.tail
  have hT (j : ℤ) : suffixHeight u T j =
      suffixHeight u (v ++ R) j - over I K j + (visits j A + visits j B : ℕ) := by
    unfold T
    rw [height_slab hA hB,pare_height hv hsv R j]
    ring
  let δ : ℤ → ℝ := fun j => over I M j - over I K j
  have hδ (j l : ℤ) (h : j ∈ I ↔ l ∈ I) : δ j = δ l := by
    simp only [δ,over_same (k:=M) h,over_same (k:=K) h]
  have hf (j : ℤ) : suffixHeight u T j ≤ suffixHeight u (v ++ R) j + δ j := by
    rw [hT]
    by_cases hj : j ∈ I
    · have : ((visits j A + visits j B : ℕ):ℝ) ≤ M := by exact_mod_cast hM j hj
      simp only [δ,over,ite_eq_left hj]
      linarith
    · rw [hO j hj]
      simp only [δ,over,ite_eq_right hj]
      push_cast
      linarith
  have hr := row_over (i:=i) hf (hδ _ _ s₁) (hδ _ _ s₂)
  have hδD (j : ℤ) : δ j - over I k j ≤ D := by
    by_cases hj : j ∈ I
    · simp only [δ,over,ite_eq_left hj,D]
      linarith
    · simp only [δ,over,ite_eq_right hj]
      linarith
  have up (j : ℤ) : suffixHeight u W' j ≤ suffixHeight u W j + D := by
    have h₁ (j : ℤ) : suffixHeight u (w' ++ (some i,true) :: T) j ≤
        suffixHeight u (w ++ (some i,true) :: (v ++ R)) j + D := by
      have h₂ := word_over (u:=u) (w:=w) (v:=(some i,true) :: T)
        (v':=(some i,true) :: (v ++ R)) (δ:=δ) hr
        (fun l hl => ⟨hδ _ _ (hsw l hl).1,hδ _ _ (hsw l hl).2⟩) j
      rw [pare_height hw hsw] at h₂
      linarith [hδD j]
    have := height_raise U h₁ j
    simpa only [W,W',T,List.append_assoc] using this
  have hl : Shifts I k p p' := by
    have h₀ : Shifts I 0 (U.foldl send (runPair y u b)) (U.foldl send (runPair y u b)) :=
      ⟨rfl,fun j => by simp [over],fun j => by simp [over]⟩
    have := pare_race hw hsw h₀
    rw [Nat.zero_add] at this
    simpa only [p,p',List.foldl_append] using this
  have hl' : Shifts I k q q' := hl.sticky s₁ s₂
  have g : Optimal p (readRow (i,true) (suffixHeight u (v ++ R))) (suffixHeight u W 0) _ :=
    prefix_optimal hy u b (U ++ w) (v ++ R) i true
  have g' : Optimal p' (readRow (i,true) (suffixHeight u T)) (suffixHeight u W' 0) _ :=
    prefix_optimal hy u b (U ++ w') T i true
  have win : paid q.original.left (suffixHeight u (v ++ R)) (q.cut+1) =
      ((suffixHeight u W 0 : ℝ) : Value) := (first_crossing g hn hc).win
  have hwin : paid q'.original.left (suffixHeight u T) (q.cut+1) =
      ((suffixHeight u W 0 + D : ℝ) : Value) := by
    rw [paid,hl'.left] at win
    rw [paid,hT,hz]
    by_cases hb : q'.original.left (q.cut+1) = ⊥
    · rw [hb] at win
      simp at win
    · obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.1 hb
      rw [← ha] at win ⊢
      have h₁ : a + over I k (q.cut+1) + suffixHeight u (v ++ R) (q.cut+1) =
          suffixHeight u W 0 := by exact_mod_cast win
      have h₂ : a + (suffixHeight u (v ++ R) (q.cut+1) - over I K (q.cut+1) + (M:ℝ)) =
          suffixHeight u W 0 + D := by
        simp only [over,ite_eq_left hI] at h₁ ⊢
        unfold D
        linarith
      exact_mod_cast h₂
  have hx : suffixHeight u W' 0 = suffixHeight u W 0 + D :=
    le_antisymm (up 0) (WithBot.coe_le_coe.1 (hwin.symm.trans_le (g'.step.left.2 ⟨_,rfl⟩)))
  have c₂ : crossed q' (suffixHeight u T) (suffixHeight u W' 0) :=
    ⟨q.cut+1,by rw [← hl'.cut]; exact lt_add_one _,by rw [hwin,hx]⟩
  have c₁ : ¬ crossed p' (readRow (i,true) (suffixHeight u T)) (suffixHeight u W' 0) := by
    rintro ⟨j,hj,h₁⟩
    refine hn ⟨j,by rw [hl.cut]; exact hj,le_antisymm (g.left.2 ⟨j,rfl⟩) ?_⟩
    rw [paid] at h₁ ⊢
    rw [hl.left]
    by_cases hb : p'.original.left j = ⊥
    · rw [hb] at h₁
      simp at h₁
    · obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.1 hb
      rw [← ha] at h₁ ⊢
      have h₂ : a + readRow (i,true) (suffixHeight u T) j = suffixHeight u W' 0 := by
        exact_mod_cast h₁
      have h₃ : suffixHeight u W 0 ≤
          a + over I k j + readRow (i,true) (suffixHeight u (v ++ R)) j := by
        linarith [hr j,hδD j]
      exact_mod_cast h₃
  exact ⟨⟨c₁,c₂⟩,congrArg (· + 1) hl'.cut.symm⟩

/-- The heights of the enlarged search after the letters X, from the race p. -/
def lineHeight (u : ℝ) (p : Race) (X : List Launch) : Profile ℝ :=
  (lineWord p X).foldr readRow fun j => u*(j:ℝ)

lemma line_cons (u : ℝ) (p : Race) (z : Launch) (X : List Launch) :
    lineHeight u p (z :: X) = readRow (assign p.cut z.1,z.2) (lineHeight u (send p z) X) := rfl

lemma line_prefix (W : List Launch)
    (h : lineHeight u (W.foldl send p) X = lineHeight u (W.foldl send p) Y) :
    lineHeight u p (W ++ X) = lineHeight u p (W ++ Y) := by
  induction W generalizing p with
  | nil => exact h
  | cons z W ih => rw [List.cons_append,List.cons_append,line_cons,line_cons,ih h]

/-- Two stays commute, and so do two launches at a distance of at least 2. -/
lemma row_far {e f : Bool} (h : e = false ∧ f = false ∨ i+2 ≤ j ∨ j+2 ≤ i) (H : Profile ℝ) :
    readRow (i,e) (readRow (j,f) H) = readRow (j,f) (readRow (i,e) H) := by
  funext t
  rcases h with ⟨rfl,rfl⟩|h
  · simp only [readRow,Bool.false_eq_true,ite_false]
    split_ifs <;> rfl
  · by_cases h₁ : t = i
    · subst h₁
      have a₁ : t ≠ j := by omega
      have a₂ : t-1 ≠ j := by omega
      have a₃ : t+1 ≠ j := by omega
      simp only [readRow,a₁,a₂,a₃,ite_true,ite_false]
    · by_cases h₂ : t = j
      · subst h₂
        have a₂ : t-1 ≠ i := by omega
        have a₃ : t+1 ≠ i := by omega
        simp only [readRow,h₁,a₂,a₃,ite_true,ite_false]
      · simp only [readRow,h₁,h₂,ite_false]

lemma cut_keep {z : Launch} (h : z.2 = true → z.1 ≠ some p.cut ∧ z.1 ≠ some (p.cut+1)) :
    (send p z).cut = p.cut := by
  obtain ⟨_|i,e⟩ := z
  · rfl
  · cases e with
    | false => simp [send,nextCut]
    | true =>
      have := h rfl
      simp only [ne_eq,Option.some.injEq] at this
      simp [send,nextCut,this]

/-- The letters of a slab: in the box, and no sticky launch at an ordinary site. -/
def Slabby (m : ℤ) (K : ℕ) (z : Launch) : Prop := (boxCode m K z).isSome ∧ (z.2 = true → z.1 = none)

lemma outer_site {z : Launch} (h : boxCode m K z = none) :
    ∃ j, z.1 = some j ∧ (j ≤ m ∨ m+K < j) := by
  obtain ⟨_|j,e⟩ := z
  · simp [boxCode] at h
  · refine ⟨j,rfl,?_⟩
    by_contra hj
    have : m < j ∧ j ≤ m+K := by omega
    simp [boxCode,this] at h

lemma outer_far (h₁ : m+2 ≤ p.cut+1) (h₂ : p.cut+1 ≤ m+K) {a : Launch}
    (ha : boxCode m K a = none) (q₁ : Quiet m [a]) (q₂ : Quiet (m+K) [a]) (he : a.2 = true) :
    a.1 ≠ some p.cut ∧ a.1 ≠ some (p.cut+1) := by
  obtain ⟨j,hj,ho⟩ := outer_site ha
  have a₁ := q₁ a (List.mem_singleton_self a) he
  have a₂ := q₂ a (List.mem_singleton_self a) he
  rw [hj] at a₁ a₂ ⊢
  simp only [ne_eq,Option.some.injEq] at a₁ a₂ ⊢
  omega

lemma slabby_cut {z : Launch} (h : Slabby m K z) : (send p z).cut = p.cut :=
  cut_keep fun e => by rw [h.2 e]; simp

/-- In the enlarged search an outer letter commutes with a letter of the slab. -/
lemma outer_row (h₁ : m+2 ≤ p.cut+1) (h₂ : p.cut+1 ≤ m+K) {a z : Launch}
    (ha : boxCode m K a = none) (q₁ : Quiet m [a]) (q₂ : Quiet (m+K) [a]) (hz : Slabby m K z)
    (H : Profile ℝ) :
    readRow (assign p.cut a.1,a.2) (readRow (assign p.cut z.1,z.2) H) =
      readRow (assign p.cut z.1,z.2) (readRow (assign p.cut a.1,a.2) H) := by
  obtain ⟨j,hj,ho⟩ := outer_site ha
  have a₁ := q₁ a (List.mem_singleton_self a)
  have a₂ := q₂ a (List.mem_singleton_self a)
  obtain ⟨a,e⟩ := a
  obtain rfl : a = some j := hj
  obtain ⟨hz₁,hz₂⟩ := hz
  simp only [ne_eq,Option.some.injEq] at a₁ a₂
  apply row_far
  obtain ⟨_|l,f⟩ := z
  · right
    cases e with
    | false => simp only [assign,imageSite]; split_ifs <;> omega
    | true =>
      have := a₁ rfl
      have := a₂ rfl
      simp only [assign,imageSite]
      split_ifs <;> omega
  · have hl : m < l ∧ l ≤ m+K := by
      by_contra hl
      simp [boxCode,hl] at hz₁
    cases f with
    | true => cases hz₂ rfl
    | false =>
      cases e with
      | false => exact Or.inl ⟨rfl,rfl⟩
      | true =>
        have := a₁ rfl
        have := a₂ rfl
        right
        simp only [assign,imageSite]
        split_ifs <;> omega

/-- An outer letter moves past letters of the slab. -/
lemma outer_past (hc : CoreSwap) (h₁ : m+2 ≤ p.cut+1) (h₂ : p.cut+1 ≤ m+K) {a : Launch}
    (ha : boxCode m K a = none) (q₁ : Quiet m [a]) (q₂ : Quiet (m+K) [a])
    (hS : ∀ z ∈ S, Slabby m K z) (X : List Launch) :
    lineHeight u p (a :: (S ++ X)) = lineHeight u p (S ++ a :: X) := by
  induction S generalizing p with
  | nil => rfl
  | cons z S ih =>
    have hz := hS z List.mem_cons_self
    have cz : (send p z).cut = p.cut := slabby_cut hz
    have ca : (send p a).cut = p.cut := cut_keep (outer_far h₁ h₂ ha q₁ q₂)
    have hz' : z.2 = true → ∀ l : ℤ, z.1 ≠ some l := fun e l => by rw [hz.2 e]; simp
    have pair (l : ℤ) (q : Quiet l [a]) : Quiet l [a,z] := by
      intro x hx e
      rcases List.mem_cons.1 hx with rfl|hx
      · exact q _ (List.mem_singleton_self _) e
      · obtain rfl := List.mem_singleton.1 hx
        exact ⟨hz' e _,hz' e _⟩
    obtain ⟨o,c⟩ := hc m K a z (Or.inl (by rw [ha,hz.1]; simp)) (pair _ q₁) (pair _ q₂) p
    have ih' := ih (p:=send p z) (by rw [cz]; exact h₁) (by rw [cz]; exact h₂)
      fun x hx => hS x (List.mem_cons_of_mem _ hx)
    have hl : lineHeight u (send (send p a) z) (S ++ X) =
        lineHeight u (send (send p z) a) (S ++ X) := by
      unfold lineHeight
      rw [line_core o c]
    rw [List.cons_append,List.cons_append,line_cons u p z,← ih',line_cons,line_cons,line_cons,cz,ca,
      hl,outer_row h₁ h₂ ha q₁ q₂ hz]

lemma Quiet.head {z : Launch} (h : Quiet m (z :: S)) : Quiet m [z] :=
  fun x hx => h x (List.mem_singleton.1 hx ▸ List.mem_cons_self)

lemma Quiet.rest {z : Launch} (h : Quiet m (z :: S)) : Quiet m S :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **slab_out.** The outer letters mixed into the slab may be read after it: the enlarged search
has the same heights. The cut stays inside the box. -/
theorem slab_out (hc : CoreSwap) (h₁ : m+2 ≤ p.cut+1) (h₂ : p.cut+1 ≤ m+K) (q₁ : Quiet m S)
    (q₂ : Quiet (m+K) S) (hS : ∀ z ∈ S, (boxCode m K z).isSome → z.2 = true → z.1 = none)
    (X : List Launch) :
    lineHeight u p (S ++ X) =
      lineHeight u p (boxLaunches m K (boxPart m K S) ++ (outerPart m K S ++ X)) := by
  induction S generalizing p with
  | nil => rfl
  | cons z S ih =>
    have hS' : ∀ x ∈ S, (boxCode m K x).isSome → x.2 = true → x.1 = none :=
      fun x hx => hS x (List.mem_cons_of_mem _ hx)
    cases hz : boxCode m K z with
    | none =>
      have ca : (send p z).cut = p.cut := cut_keep (outer_far h₁ h₂ hz q₁.head q₂.head)
      have ih' := ih (p:=send p z) (by rw [ca]; exact h₁) (by rw [ca]; exact h₂) q₁.rest q₂.rest hS'
      have e₁ : boxPart m K (z :: S) = boxPart m K S := by simp [boxPart,hz]
      have e₂ : outerPart m K (z :: S) = z :: outerPart m K S := by simp [outerPart,hz]
      have hI : ∀ x ∈ boxLaunches m K (boxPart m K S), Slabby m K x := by
        intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hx
        obtain ⟨x,hx,hx'⟩ := List.mem_filterMap.1 ha
        rw [decode_code hx']
        exact ⟨by rw [hx']; rfl,hS' x hx (by rw [hx']; rfl)⟩
      rw [e₁,e₂,List.cons_append,line_cons,ih',← line_cons,
        outer_past hc h₁ h₂ hz q₁.head q₂.head hI,List.cons_append]
    | some a =>
      have hs : Slabby m K z := ⟨by rw [hz]; rfl,hS z List.mem_cons_self (by rw [hz]; rfl)⟩
      have cz : (send p z).cut = p.cut := slabby_cut hs
      have ih' := ih (p:=send p z) (by rw [cz]; exact h₁) (by rw [cz]; exact h₂) q₁.rest q₂.rest hS'
      have e₁ : boxLaunches m K (boxPart m K (z :: S)) =
          z :: boxLaunches m K (boxPart m K S) := by
        simp only [boxPart,List.filterMap_cons,hz,boxLaunches,List.map_cons,decode_code hz]
      have e₂ : outerPart m K (z :: S) = outerPart m K S := by simp [outerPart,hz]
      rw [e₁,e₂,List.cons_append,line_cons,ih',← line_cons,List.cons_append]

end TetrominoDeposition.Mix
