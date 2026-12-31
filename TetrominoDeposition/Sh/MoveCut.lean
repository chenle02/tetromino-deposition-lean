/-
Le Chen. T:sh-order: the cut of two competing searches with a move
reward. Book, Chapter 20. The proof follows the one-cell modules of `Cell.wordCompetition`,
with the offer Z i to a neighbour replaced by Z i + ρ.
-/
module
public import TetrominoDeposition.Sh.MoveSearchTarget
public import TetrominoDeposition.Cell.CompetitionClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Function

namespace TetrominoDeposition.Sh.MoveSearch

open Graphical Cell Cell.Competition

variable {ρ : ℝ} {Z : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

/-! ### One ring -/

lemma at_launch (ρ : ℝ) (Z : Board) (i : ℤ) (e : Bool) : spread ρ Z i e i = Z i + 1 :=
  ite_eq_left rfl

lemma at_neighbor (ρ : ℝ) (Z : Board) (h : j = i-1 ∨ j = i+1) :
    spread ρ Z i true j = max (Z j) (Z i + (ρ : Value)) := by
  rw [spread, ite_eq_right (by omega), ite_eq_left ⟨rfl,h⟩]

lemma at_other (ρ : ℝ) (Z : Board) (h : j ≠ i) (ha : e = true → j ≠ i-1 ∧ j ≠ i+1) :
    spread ρ Z i e j = Z j := by
  rw [spread, ite_eq_right h, ite_eq_right]
  rintro ⟨he,hj⟩
  obtain ⟨hl,hr⟩ := ha he
  exact hj.elim hl hr

lemma spread_floor (ρ : ℝ) (Z : Board) (i j : ℤ) (e : Bool) : Z j ≤ spread ρ Z i e j := by
  unfold spread
  split
  · subst j
    simpa using add_le_add (le_refl (Z i)) (zero_le_one' Value)
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma spread_inert (ρ : ℝ) (hi : Z i = ⊥) (e : Bool) : spread ρ Z i e = Z := by
  funext j
  by_cases h : j = i
  · subst j
    simp [at_launch,hi]
  · simp [spread,h,hi]

/-! ### The two colours -/

lemma left_more (h : LeftAt Y V j) (i : ℤ) (e : Bool) : LeftAt Y (act ρ V i e) j :=
  ⟨h.1,h.2.trans (spread_floor _ _ _ _ _)⟩

lemma right_more (h : RightAt Y V j) (i : ℤ) (e : Bool) : RightAt Y (act ρ V i e) j :=
  ⟨h.1,h.2.trans (spread_floor _ _ _ _ _)⟩

lemma left_still (h : LeftAt Y V j) (v : ℤ) (he : j ≠ i)
    (ha : e = true → j ≠ i-1 ∧ j ≠ i+1) : LeftAt (act ρ Y i e) (act ρ V v e) j := by
  simpa only [LeftAt,act,at_other _ _ he ha] using left_more (ρ := ρ) h v e

lemma right_still (h : RightAt Y V j) (v : ℤ) (he : j ≠ i)
    (ha : e = true → j ≠ i-1 ∧ j ≠ i+1) : RightAt (act ρ Y i e) (act ρ V v e) j := by
  simpa only [RightAt,act,at_other _ _ he ha] using right_more (ρ := ρ) h v e

lemma left_step (h : LeftAt Y V j) (hi : LeftAt Y V i) (e : Bool) :
    LeftAt (act ρ Y i e) (act ρ V i e) j := by
  by_cases he : j = i
  · subst j
    simp only [LeftAt,act,at_launch]
    exact ⟨add_le_add hi.1 le_rfl, add_le_add hi.2 le_rfl⟩
  by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
  · rcases hn with ⟨rfl,hn⟩
    simp only [LeftAt,act,at_neighbor _ _ hn]
    exact ⟨max_le_max h.1 (add_le_add hi.1 le_rfl),max_le_max h.2 (add_le_add hi.2 le_rfl)⟩
  exact left_still h _ he (by grind)

/-- A strict lead is kept after adding one finite reward to both scores. -/
lemma lead_add {a b : Value} (h : a = ⊥ ∨ a < b) (r : ℝ) :
    a + (r : Value) = ⊥ ∨ a + (r : Value) < b + (r : Value) := by
  rcases h with hb|hlt
  · left; simp [hb]
  · exact .inr ((WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot)).mpr hlt)

lemma right_step (h : RightAt Y V j) (hi : RightAt Y V i) (e : Bool) :
    RightAt (act ρ Y i e) (act ρ V (i+1) e) j := by
  by_cases he : j = i
  · subst j
    simp only [RightAt,act,at_launch]
    exact ⟨lead_add hi.1 1,add_le_add hi.2 le_rfl⟩
  by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
  · rcases hn with ⟨rfl,hn⟩
    have hn' : j+1 = i+1-1 ∨ j+1 = i+1+1 := by omega
    simp only [RightAt,act,at_neighbor _ _ hn,at_neighbor _ _ hn']
    exact ⟨right_both h.1 (lead_add hi.1 ρ),max_le_max h.2 (add_le_add hi.2 le_rfl)⟩
  exact right_still h _ he (by grind)

/-! ### Rings next to the cut -/

/-- The left source takes the next site on equality, provided the sender is reached. -/
lemma take_from_left (hl : LeftAt Y V k)
    (h : Cell.Competition.score Y (k+1) ≤ Cell.Competition.score Y k + (ρ : Value)) :
    LeftAt (act ρ Y k true) (act ρ V k true) (k+1) := by
  rw [hl.score_eq] at h
  have hl' : Y.left (k+1) ≤ Y.left k + (ρ : Value) := (le_max_left _ _).trans h
  have hr' : Y.right (k+1) ≤ Y.left k + (ρ : Value) := (le_max_right _ _).trans h
  simp only [LeftAt,act,at_neighbor _ _ (show k+1 = k-1 ∨ k+1 = k+1 from Or.inr rfl),
    max_eq_right hl']
  exact ⟨max_le hr' (add_le_add hl.1 le_rfl),(add_le_add hl.2 le_rfl).trans (le_max_right _ _)⟩

lemma keep_right (hl : LeftAt Y V k) (hr : RightAt Y V (k+1))
    (h : ¬(Cell.Competition.score Y k ≠ ⊥ ∧
      Cell.Competition.score Y (k+1) ≤ Cell.Competition.score Y k + (ρ : Value))) :
    RightAt (act ρ Y k true) (act ρ V k true) (k+1) := by
  rw [hl.score_eq,hr.score_eq] at h
  have hlt : Y.left k + (ρ : Value) = ⊥ ∨ Y.left k + (ρ : Value) < Y.right (k+1) := by
    by_cases hb : Y.left k = ⊥
    · left; simp [hb]
    · exact .inr (lt_of_not_ge fun hg => h ⟨hb,hg⟩)
  have he : Y.right k + (ρ : Value) ≤ Y.right (k+1) :=
    (add_le_add hl.1 le_rfl).trans (hlt.elim (fun e => le_trans (le_of_eq e) bot_le) le_of_lt)
  simp only [RightAt,act,at_neighbor _ _ (show k+1 = k-1 ∨ k+1 = k+1 from Or.inr rfl),
    max_eq_left he]
  refine ⟨?_, hr.2.trans (spread_floor _ _ _ _ _)⟩
  simpa using right_both hr.1 hlt

lemma take_from_right (hl : LeftAt Y V k) (hr : RightAt Y V (k+1))
    (h : Cell.Competition.score Y k < Cell.Competition.score Y (k+1) + (ρ : Value)) :
    RightAt (act ρ Y (k+1) true) (act ρ V (k+1+1) true) k := by
  rw [hl.score_eq,hr.score_eq] at h
  have hne : Y.right (k+1) ≠ ⊥ := by
    intro hb
    simp [hb] at h
  have hlt := (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := ρ))).mpr (hr.lt hne)
  have h₁ : k = k+1-1 ∨ k = k+1+1 := by omega
  have h₂ : k+1 = k+1+1-1 ∨ k+1 = k+1+1+1 := by omega
  simp only [RightAt,act,at_neighbor _ _ h₁,at_neighbor _ _ h₂,max_eq_right (hl.1.trans h.le)]
  exact ⟨Or.inr (max_lt h hlt),(add_le_add hr.2 le_rfl).trans (le_max_right _ _)⟩

lemma keep_left (hl : LeftAt Y V k)
    (h : Cell.Competition.score Y (k+1) + (ρ : Value) ≤ Cell.Competition.score Y k) :
    LeftAt (act ρ Y (k+1) true) (act ρ V (k+1+1) true) k := by
  rw [hl.score_eq] at h
  have hl' : Y.left (k+1) + (ρ : Value) ≤ Y.left k :=
    (add_le_add (le_max_left _ _) le_rfl).trans h
  have hr' : Y.right (k+1) + (ρ : Value) ≤ Y.left k :=
    (add_le_add (le_max_right _ _) le_rfl).trans h
  have h₁ : k = k+1-1 ∨ k = k+1+1 := by omega
  simp only [LeftAt,act,at_neighbor _ _ h₁,max_eq_left hl']
  exact ⟨max_le hl.1 hr',hl.2.trans (spread_floor _ _ _ _ _)⟩

lemma left_taken (g : Aligned Y V k) (h : nextCut ρ (Cell.Competition.score Y) k i e < j)
    (hj : j ≤ k) : RightAt (act ρ Y i e) (act ρ V (imageSite k i) e) j := by
  unfold nextCut at h
  split_ifs at h with ha hb
  · omega
  · obtain ⟨rfl,rfl,hh⟩ := hb
    have : j = k := by omega
    subst j
    rw [imageSite, ite_eq_right (by omega)]
    exact take_from_right (g.1 _ le_rfl) (g.2 _ (by omega)) hh
  · omega

lemma right_taken (g : Aligned Y V k) (h : j ≤ nextCut ρ (Cell.Competition.score Y) k i e)
    (hj : k < j) : LeftAt (act ρ Y i e) (act ρ V (imageSite k i) e) j := by
  unfold nextCut at h
  split_ifs at h with ha hb
  · obtain ⟨rfl,hi,_,hh⟩ := ha
    subst i
    have : j = k+1 := by omega
    subst j
    rw [imageSite, ite_eq_left le_rfl]
    exact take_from_left (g.1 _ le_rfl) hh
  · omega
  · omega

lemma aligned_left (g : Aligned Y V k) (hj : j ≤ nextCut ρ (Cell.Competition.score Y) k i e) :
    LeftAt (act ρ Y i e) (act ρ V (imageSite k i) e) j := by
  by_cases hl : j ≤ k
  swap
  · exact right_taken g hj (by omega)
  rw [imageSite]
  split
  next h => exact left_step (g.1 _ hl) (g.1 _ h) _
  next h =>
    by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
    · obtain ⟨rfl,hn⟩ := hn
      have hi : i = k+1 := by omega
      have hh : j = k := by omega
      subst i j
      apply keep_left (g.1 _ le_rfl)
      by_contra! hlt
      have ht : nextCut ρ (Cell.Competition.score Y) k (k+1) true = k-1 := by
        simp [nextCut,hlt]
      omega
    exact left_still (g.1 _ hl) _ (by omega) (by grind)

lemma aligned_right (g : Aligned Y V k) (hj : nextCut ρ (Cell.Competition.score Y) k i e < j) :
    RightAt (act ρ Y i e) (act ρ V (imageSite k i) e) j := by
  by_cases hr : k < j
  swap
  · exact left_taken g hj (by omega)
  rw [imageSite]
  split
  next h =>
    by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
    · obtain ⟨rfl,hn⟩ := hn
      have hi : i = k := by omega
      have hh : j = k+1 := by omega
      subst i j
      apply keep_right (g.1 _ le_rfl) (g.2 _ (by omega))
      intro he
      have ht : nextCut ρ (Cell.Competition.score Y) k k true = k+1 :=
        ite_eq_left ⟨rfl,rfl,he⟩
      omega
    exact right_still (g.2 _ hr) _ (by omega) (by grind)
  next h => exact right_step (g.2 _ hr) (g.2 _ (by omega)) _

lemma aligned_send (p : Race) (h : Aligned p.original p.enlarged p.cut) (z : Launch) :
    Aligned (send ρ p z).original (send ρ p z).enlarged (send ρ p z).cut := by
  rcases z with ⟨_|i,e⟩
  · exact ⟨fun j hj => left_more (h.1 j hj) _ e,fun j hj => right_more (h.2 j hj) _ e⟩
  · exact ⟨fun _ => aligned_left h,fun _ => aligned_right h⟩

lemma aligned_fold (w : List Launch) (p : Race) (h : Aligned p.original p.enlarged p.cut) :
    let q := w.foldl (send ρ) p
    Aligned q.original q.enlarged q.cut := by
  induction w generalizing p with
  | nil => exact h
  | cons z w ih => exact ih (send ρ p z) (aligned_send p h z)

/-! ### The vacancy -/

lemma spread_image (ρ : ℝ) (Z : Board) (e : Bool)
    (h : ¬(i = k ∧ j = k+1)) (h' : ¬(i = k+1 ∧ j = k)) :
    spread ρ (insertValue Z k ⊥) (imageSite k i) e (imageSite k j) = spread ρ Z i e j := by
  simp only [spread, insert_image, (image_inj k).eq_iff, image_neighbor h h']

lemma cut_range (ρ : ℝ) (Z : Board) (k i : ℤ) (e : Bool) :
    k-1 ≤ nextCut ρ Z k i e ∧ nextCut ρ Z k i e ≤ k+1 := by
  unfold nextCut
  split_ifs <;> omega

lemma vacancy_far (ρ : ℝ) (Z : Board) (e : Bool) (h : j < k ∨ k+2 < j) :
    spread ρ (insertValue Z k ⊥) (imageSite k i) e j =
      insertValue (spread ρ Z i e) (nextCut ρ Z k i e) (residual ρ Z k i e) j := by
  obtain ⟨hl,hr⟩ := cut_range ρ Z k i e
  rcases h with h|h
  · rw [insert_left _ _ (by omega)]
    have eq : imageSite k j = j := ite_eq_left (by omega)
    have hh := spread_image (i := i) (j := j) (k := k) ρ Z e (by omega) (by omega)
    rwa [eq] at hh
  · rw [insert_right _ _ (by omega)]
    have eq : imageSite k (j-1) = j := by
      rw [imageSite, ite_eq_right (by omega)]
      omega
    have hh := spread_image (i := i) (j := j-1) (k := k) ρ Z e (by omega) (by omega)
    rwa [eq] at hh

lemma vacancy_quiet (ρ : ℝ) (Z : Board) (h : e = true → i ≠ k ∧ i ≠ k+1) :
    spread ρ (insertValue Z k ⊥) (imageSite k i) e =
      insertValue (spread ρ Z i e) (nextCut ρ Z k i e) (residual ρ Z k i e) := by
  have hc : nextCut ρ Z k i e = k := by
    unfold nextCut
    split_ifs <;> grind
  have hr : residual ρ Z k i e = ⊥ := by
    rw [residual, ite_eq_right (by grind), ite_eq_right (by grind)]
  rw [hc,hr]
  funext j
  obtain ⟨u,rfl⟩ := (assign_bij k).surjective j
  cases u with
  | none =>
    change spread ρ _ _ _ (k+1) = insertValue _ _ _ (k+1)
    rw [at_other _ _ (image_ne k i).symm,insert_mid,insert_mid]
    intro he
    obtain ⟨h₁,h₂⟩ := h he
    unfold imageSite
    split <;> omega
  | some z =>
    change spread ρ _ _ _ (imageSite k z) = insertValue _ _ _ (imageSite k z)
    rw [insert_image]
    cases e with
    | false => simp only [spread, insert_image, (image_inj k).eq_iff, Bool.false_eq_true,
        false_and, ite_false]
    | true =>
      obtain ⟨h₁,h₂⟩ := h rfl
      exact spread_image ρ Z true (by omega) (by omega)

lemma vacancy_right (ρ : ℝ) (Z : Board) (k : ℤ) :
    spread ρ (insertValue Z k ⊥) (imageSite k k) true =
      insertValue (spread ρ Z k true) (nextCut ρ Z k k true) (residual ρ Z k k true) := by
  funext j
  by_cases hr : j < k ∨ k+2 < j
  · exact vacancy_far ρ Z true hr
  have ha : imageSite k k = k := ite_eq_left le_rfl
  have hb : insertValue Z k ⊥ k = Z k := insert_left _ _ le_rfl
  have hd : insertValue Z k ⊥ (k+2) = Z (k+1) := by
    rw [insert_right _ _ (by omega),show k+2-1 = k+1 by omega]
  have hc : residual ρ Z k k true = min (Z k + (ρ : Value)) (Z (k+1)) := by simp [residual]
  have hz (h : ¬(Z k ≠ ⊥ ∧ Z (k+1) ≤ Z k + (ρ : Value))) : Z k + (ρ : Value) ≤ Z (k+1) := by
    by_cases hb : Z k = ⊥
    · simp [hb]
    · exact le_of_not_ge fun hg => h ⟨hb,hg⟩
  rw [ha,hc]
  rcases show j = k ∨ j = k+1 ∨ j = k+2 by omega with rfl|rfl|rfl
  · rw [at_launch,hb,insert_left,at_launch]
    unfold nextCut
    split_ifs <;> omega
  · rw [at_neighbor _ _ (Or.inr rfl),hb,insert_mid,max_eq_right bot_le]
    by_cases h : Z k ≠ ⊥ ∧ Z (k+1) ≤ Z k + (ρ : Value)
    · have hm : nextCut ρ Z k k true = k+1 := ite_eq_left ⟨rfl,rfl,h⟩
      rw [hm,insert_left _ _ le_rfl,at_neighbor _ _ (Or.inr rfl),max_eq_right h.2]
    · have hn : nextCut ρ Z k k true = k := by simp [nextCut,h]
      rw [hn,insert_mid,min_eq_left (hz h)]
  · rw [at_other _ _ (by omega) (by intro; constructor <;> omega),hd]
    by_cases h : Z k ≠ ⊥ ∧ Z (k+1) ≤ Z k + (ρ : Value)
    · have hm : nextCut ρ Z k k true = k+1 := ite_eq_left ⟨rfl,rfl,h⟩
      rw [hm,show k+2 = k+1+1 by omega,insert_mid,min_eq_right h.2]
    · have hn : nextCut ρ Z k k true = k := by simp [nextCut,h]
      rw [hn,insert_right _ _ (by omega),show k+2-1 = k+1 by omega,
        at_neighbor _ _ (Or.inr rfl),max_eq_left (hz h)]

lemma vacancy_left (ρ : ℝ) (Z : Board) (k : ℤ) :
    spread ρ (insertValue Z k ⊥) (imageSite k (k+1)) true =
      insertValue (spread ρ Z (k+1) true) (nextCut ρ Z k (k+1) true)
        (residual ρ Z k (k+1) true) := by
  funext j
  by_cases hr : j < k ∨ k+2 < j
  · exact vacancy_far ρ Z true hr
  have ha : imageSite k (k+1) = k+2 := by rw [imageSite, ite_eq_right (by omega)]; omega
  have hb : insertValue Z k ⊥ k = Z k := insert_left _ _ le_rfl
  have hd : insertValue Z k ⊥ (k+2) = Z (k+1) := by
    rw [insert_right _ _ (by omega),show k+2-1 = k+1 by omega]
  have hc : residual ρ Z k (k+1) true = min (Z k) (Z (k+1) + (ρ : Value)) := by simp [residual]
  have hn : nextCut ρ Z k (k+1) true = if Z k < Z (k+1) + (ρ : Value) then k-1 else k := by
    simp [nextCut]
  rw [ha,hc,hn]
  rcases show j = k ∨ j = k+1 ∨ j = k+2 by omega with rfl|rfl|rfl
  · rw [at_other _ _ (by omega) (by intro; constructor <;> omega),hb]
    split
    next h =>
      rw [min_eq_left h.le,insertValue,ite_eq_right (by omega),ite_eq_left (by omega)]
    next h =>
      rw [insert_left _ _ le_rfl,at_neighbor _ _ (Or.inl (by omega)),
        max_eq_left (le_of_not_gt h)]
  · rw [at_neighbor _ _ (Or.inl (by omega)),hd,insert_mid,max_eq_right bot_le]
    split
    next h =>
      rw [insert_right _ _ (by omega), add_sub_cancel_right,at_neighbor _ _ (Or.inl (by omega)),
        max_eq_right h.le]
    next h => rw [insert_mid,min_eq_right (le_of_not_gt h)]
  · rw [at_launch,hd,insert_right _ _ (by split <;> omega),
      show k+2-1 = k+1 by omega,at_launch]

lemma vacancy (ρ : ℝ) (Z : Board) (k i : ℤ) (e : Bool) :
    spread ρ (insertValue Z k ⊥) (imageSite k i) e =
      insertValue (spread ρ Z i e) (nextCut ρ Z k i e) (residual ρ Z k i e) := by
  by_cases h : e = true ∧ (i = k ∨ i = k+1)
  · rcases h with ⟨rfl,rfl|rfl⟩
    · exact vacancy_right ρ Z _
    · exact vacancy_left ρ Z _
  exact vacancy_quiet ρ Z (by grind)

end MoveSearch

open Cell Cell.Competition in
theorem moveCompetition : MoveCompetition := fun ρ =>
  ⟨fun _ _ e => MoveSearch.spread_inert ρ (insert_mid _ _ _) e, MoveSearch.vacancy ρ,
    fun n hn a w => dominates_of_aligned _
      (MoveSearch.aligned_fold w (beginRace n a) (aligned_start n hn a))⟩

end TetrominoDeposition.Sh
