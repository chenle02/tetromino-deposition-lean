/-
Le Chen. The slab move in one time window. The word before the window and the word after it
are arbitrary. No sticky launch of the window crosses the ends of the box I. Paths in the box
lose all deleted layers and gain at most the largest count of the slab, paths outside keep
their score. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.SlabPrice

@[expose] public section
noncomputable section

open scoped Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

/-- No sticky launch of the word crosses the ends of I. -/
def Sealed (I : Set ℤ) (w : List Launch) : Prop :=
  ∀ i, (some i,true) ∈ w → (i-1 ∈ I ↔ i ∈ I) ∧ (i+1 ∈ I ↔ i ∈ I)

/-- The same sticky launches in the same order. Between them each site of I loses the same
number of stays and the other sites lose none. K is the total loss. -/
inductive Pare (I : Set ℤ) : ℕ → List Launch → List Launch → Prop
  | nil : Pare I 0 [] []
  | sticky (z : Option ℤ) {K : ℕ} {w w' : List Launch} :
      Pare I K w w' → Pare I K ((z,true) :: w) ((z,true) :: w')
  | run {k K : ℕ} {A A' w w' : List Launch} :
      (∀ a ∈ A, a.2 = false) → (∀ a ∈ A', a.2 = false) →
      (∀ j ∈ I, visits j A = visits j A' + k) → (∀ j ∉ I, visits j A = visits j A') →
      Pare I K w w' → Pare I (k+K) (A ++ w) (A' ++ w')

/-- The number k in the box and zero outside. -/
def over (I : Set ℤ) (k : ℕ) (j : ℤ) : ℝ := if j ∈ I then k else 0

variable {p q : Race} {f g : Profile ℝ} {δ : ℤ → ℝ} {u b : ℝ} {y i j m n : ℤ} {I : Set ℤ}
  {k K M : ℕ} {A B U R w w' v v' : List Launch}

lemma quiet_sealed (hm : Quiet m w) (hn : Quiet n w) : Sealed (Set.Ioc m n) w := by
  intro i hi
  have h₁ : i ≠ m ∧ i ≠ m+1 :=
    ⟨fun e => (hm _ hi rfl).1 (congrArg some e),fun e => (hm _ hi rfl).2 (congrArg some e)⟩
  have h₂ : i ≠ n ∧ i ≠ n+1 :=
    ⟨fun e => (hn _ hi rfl).1 (congrArg some e),fun e => (hn _ hi rfl).2 (congrArg some e)⟩
  simp only [Set.mem_Ioc]
  omega

lemma over_add : over I (k+K) j = over I k j + over I K j := by
  unfold over
  split_ifs <;> simp

lemma over_same (h : m ∈ I ↔ n ∈ I) : over I k m = over I k n := by simp [over,h]

lemma Sealed.tail {z : Launch} (h : Sealed I (z :: w)) : Sealed I w :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

lemma Sealed.right (h : Sealed I (A ++ w)) : Sealed I w :=
  fun i hi => h i (List.mem_append_right _ hi)

lemma Sealed.left (h : Sealed I (A ++ w)) : Sealed I A :=
  fun i hi => h i (List.mem_append_left _ hi)

/-- One row, with a shift that is the same at the sites the row compares. -/
lemma row_over (hf : ∀ j, f j ≤ g j + δ j) (hl : δ (i-1) = δ i) (hr : δ (i+1) = δ i) (j : ℤ) :
    readRow (i,true) f j ≤ readRow (i,true) g j + δ j := by
  by_cases h : j = i
  · subst j
    simp only [readRow,ite_true]
    have h₀ := hf i
    have h₁ := hf (i-1)
    have h₂ := hf (i+1)
    rw [hl] at h₁
    rw [hr] at h₂
    rw [← max_add_add_right,← max_add_add_right]
    exact max_le_max (by linarith) (max_le_max h₁ h₂)
  · simpa only [readRow,ite_eq_right h] using hf j

lemma word_over (hf : ∀ j, suffixHeight u v j ≤ suffixHeight u v' j + δ j)
    (hw : ∀ i, (some i,true) ∈ w → δ (i-1) = δ i ∧ δ (i+1) = δ i) (j : ℤ) :
    suffixHeight u (w ++ v) j ≤ suffixHeight u (w ++ v') j + δ j := by
  induction w generalizing j with
  | nil => exact hf j
  | cons a w ih =>
    have ih' := ih fun i hi => hw i (List.mem_cons_of_mem _ hi)
    rcases a with ⟨_|i,_|_⟩
    · exact ih' j
    · exact ih' j
    · change readRow (i,false) (suffixHeight u (w ++ v)) j ≤
        readRow (i,false) (suffixHeight u (w ++ v')) j + δ j
      have := ih' j
      by_cases h : j = i
      · subst j
        simp only [readRow,ite_true]
        simp only [Bool.false_eq_true,ite_false]
        linarith
      · simpa only [readRow,ite_eq_right h] using this
    · obtain ⟨h₁,h₂⟩ := hw i List.mem_cons_self
      exact row_over ih' h₁ h₂ j

/-- Heights lose the deleted layers in the box and nothing outside. -/
theorem pare_height (ht : Pare I K w w') (hs : Sealed I w) (R : List Launch) (j : ℤ) :
    suffixHeight u (w ++ R) j = suffixHeight u (w' ++ R) j + over I K j := by
  induction ht generalizing j with
  | nil => simp [over]
  | @sticky z K w w' _ ih =>
    have ih' := ih hs.tail
    rcases z with _|i
    · exact ih' j
    · obtain ⟨h₁,h₂⟩ := hs i List.mem_cons_self
      have e₁ := over_same (k:=K) h₁
      have e₂ := over_same (k:=K) h₂
      apply le_antisymm
      · exact row_over (δ:=over I K) (fun j => (ih' j).le) e₁ e₂ j
      · have := row_over (i:=i) (δ:=fun j => -over I K j) (f:=suffixHeight u (w' ++ R))
          (g:=suffixHeight u (w ++ R)) (fun j => by linarith [ih' j]) (by simp [e₁])
          (by simp [e₂]) j
        change readRow (i,true) (suffixHeight u (w' ++ R)) j + _ ≤
          readRow (i,true) (suffixHeight u (w ++ R)) j
        linarith
  | @run k K A A' w w' hA hA' hi ho _ ih =>
    rw [List.append_assoc,List.append_assoc,height_run hA,height_run hA',ih hs.right,over_add]
    by_cases hj : j ∈ I
    · rw [hi j hj]
      simp only [over,ite_eq_left hj]
      push_cast
      ring
    · rw [ho j hj]
      simp only [over,ite_eq_right hj]
      ring

/-- Two races with the same cut. The boards differ by k in the box and agree outside. -/
structure Shifts (I : Set ℤ) (k : ℕ) (p q : Race) : Prop where
  cut : p.cut = q.cut
  left : ∀ j, p.original.left j = q.original.left j + ((over I k j : ℝ) : Value)
  right : ∀ j, p.original.right j = q.original.right j + ((over I k j : ℝ) : Value)

lemma shift_spread {Z Z' : Board} (hz : ∀ j, Z j = Z' j + ((over I k j : ℝ) : Value))
    (h₁ : i-1 ∈ I ↔ i ∈ I) (h₂ : i+1 ∈ I ↔ i ∈ I) (j : ℤ) :
    spread Z i true j = spread Z' i true j + ((over I k j : ℝ) : Value) := by
  by_cases hj : j = i
  · subst j
    rw [at_launch,at_launch,hz,add_right_comm]
  by_cases hn : j = i-1 ∨ j = i+1
  · have e : over I k j = over I k i := by
      rcases hn with rfl|rfl
      · exact over_same h₁
      · exact over_same h₂
    rw [at_neighbor _ hn,at_neighbor _ hn,hz j,hz i,e,max_add_add_right]
  · rw [at_other _ hj fun _ => not_or.1 hn,at_other _ hj fun _ => not_or.1 hn,hz]

lemma Shifts.sticky (hl : Shifts I k p q) (h₁ : i-1 ∈ I ↔ i ∈ I) (h₂ : i+1 ∈ I ↔ i ∈ I) :
    Shifts I k (send p (some i,true)) (send q (some i,true)) := by
  refine ⟨?_,shift_spread hl.left h₁ h₂,shift_spread hl.right h₁ h₂⟩
  have hs (j : ℤ) : score p.original j =
      score q.original j + ((over I k j : ℝ) : Value) := by
    unfold Competition.score
    rw [hl.left j,hl.right j,max_add_add_right]
  change nextCut _ _ i true = nextCut _ _ i true
  rw [hl.cut]
  by_cases hi : i = q.cut ∨ i = q.cut+1
  · have e : over I k (q.cut+1) = over I k q.cut := by
      rcases hi with rfl|rfl
      · exact over_same h₂
      · rw [add_sub_cancel_right] at h₁
        exact (over_same h₁).symm
    have hb : score p.original q.cut = ⊥ ↔ score q.original q.cut = ⊥ := by
      rw [hs]
      simp
    have ho : score p.original (q.cut+1) ≤ score p.original q.cut ↔
        score q.original (q.cut+1) ≤ score q.original q.cut := by
      rw [hs,hs,e]
      exact WithBot.add_le_add_iff_right (by simp)
    unfold nextCut
    simp only [ne_eq,hb,ho,← not_le]
  · obtain ⟨a,b⟩ := not_or.1 hi
    unfold nextCut
    simp [a,b]

/-- The race after the pared word: the same cut, and boards that differ in the box only. -/
theorem pare_race (ht : Pare I K w w') (hs : Sealed I w) (hl : Shifts I k p q) :
    Shifts I (k+K) (w.foldl send p) (w'.foldl send q) := by
  induction ht generalizing p q k with
  | nil => exact hl
  | @sticky z K w w' _ ih =>
    refine ih hs.tail ?_
    rcases z with _|i
    · exact ⟨hl.cut,hl.left,hl.right⟩
    · obtain ⟨h₁,h₂⟩ := hs i List.mem_cons_self
      exact hl.sticky h₁ h₂
  | @run m K A A' w w' hA hA' hi ho _ ih =>
    rw [List.foldl_append,List.foldl_append,← add_assoc]
    obtain ⟨hc,h₁,h₂⟩ := board_run hA p
    obtain ⟨hc',h₁',h₂'⟩ := board_run hA' q
    have hj (j : ℤ) : over I k j + visits j A = visits j A' + over I (k+m) j := by
      rw [over_add]
      by_cases hj : j ∈ I
      · rw [hi j hj]
        simp only [over,ite_eq_left hj]
        push_cast
        ring
      · rw [ho j hj]
        simp only [over,ite_eq_right hj]
        ring
    refine ih hs.right ⟨by rw [hc,hc',hl.cut],fun j => ?_,fun j => ?_⟩
    · rw [h₁,h₁',hl.left j,add_assoc,add_assoc,← WithBot.coe_add,← WithBot.coe_add,hj]
    · rw [h₂,h₂',hl.right j,add_assoc,add_assoc,← WithBot.coe_add,← WithBot.coe_add,hj]

/-- **The slab move in one window.** U and R are arbitrary words before and after the window. The
window has its first crossing at a launch i with the path in the box. The gain of the new word at
the same price is at least the lead of the vacancy less the old price gap. -/
theorem window_profit (hy : 1 ≤ y) (hu : 0 ≤ u) (U R A B : List Launch) (i : ℤ)
    (hA : ∀ a ∈ A, a.2 = false) (hB : ∀ a ∈ B, a.2 = false)
    (hw : Pare I k w w') (hv : Pare I K v v') (hs : Sealed I (w ++ (some i,true) :: v))
    (hK : k+K ≤ M) :
    let W := (U ++ w) ++ (some i,true) :: (v ++ R)
    let W' := (U ++ w') ++ (some i,true) :: slab A B (v' ++ R)
    let p := (U ++ w).foldl send (runPair y u b)
    let q := send p (some i,true)
    ¬ crossed p (readRow (i,true) (suffixHeight u (v ++ R))) (suffixHeight u W 0) →
    crossed q (suffixHeight u (v ++ R)) (suffixHeight u W 0) →
    q.cut+1 ∈ I →
    (∀ j ∈ I, visits j A + visits j B ≤ M) → (∀ j ∉ I, visits j A + visits j B = 0) →
    visits (q.cut+1) A + visits (q.cut+1) B = M →
    lead (q.cut+1) A - (suffixHeight u W y - u*y + b - suffixHeight u W 0) ≤
      priced (y+1) u b (lineWord (runPair y u b) W') - priced y u b (keepOrdinary W') := by
  intro W W' p q hn hc hI hM hO hz
  let T := slab A B (v' ++ R)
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
  have h₂ := wide_gain (b:=b) hy hu (U ++ w') A (B ++ (v' ++ R)) i true hA c₁ c₂
  have cut : (send ((U ++ w').foldl send (runPair y u b)) (some i,true)).cut = q.cut :=
    hl'.cut.symm
  rw [cut] at h₂
  have hg : suffixHeight u W 0 < suffixHeight u W y - u*y + b := crossed_gap g.step hc
  have hp : priced y u b (keepOrdinary W') ≤
      suffixHeight u W' 0 + (suffixHeight u W y - u*y + b - suffixHeight u W 0) := by
    change max (suffixHeight u W' 0) (suffixHeight u W' y - u*y + b) ≤ _
    refine max_le ?_ ?_ <;> linarith [up y]
  change suffixHeight u W' 0 + lead (q.cut+1) A ≤ priced (y+1) u b (lineWord (runPair y u b) W')
    at h₂
  linarith

end TetrominoDeposition.Mix
