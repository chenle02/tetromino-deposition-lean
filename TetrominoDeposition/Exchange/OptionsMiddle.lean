/-
Le Chen. The two steps of an option at time zero pay at most one and move the site by at
most two. The outer pieces of an option path are ordinary. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsTarget
public import TetrominoDeposition.Exchange.CommonSlab
public import TetrominoDeposition.Shells.LineInput.Zero

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Shells

variable {X : Cell.AxisZ} {o : ZeroOption} {p : History} {d : Decision}

lemma before_between : before 0 < between := by
  rw [before,between,Prod.Lex.toLex_lt_toLex]; simp

lemma between_after : between < after 0 := by
  rw [after,between,Prod.Lex.toLex_lt_toLex]; simp

lemma time_le {a b : Layer} (h : a ≤ b) : time a ≤ time b := by
  rcases Prod.Lex.toLex_le_toLex.mp h with h | ⟨h,-⟩
  · exact h.le
  · exact h.le

lemma traced_near : ∀ (l : List ℤ) (y : ℤ) (k : ℕ), (∀ m ∈ l, |m| ≤ 1) →
    |Cell.tracedSites l y k - y| ≤ l.length := by
  intro l
  induction l with
  | nil => intro y k _; simp [Cell.tracedSites]
  | cons c l ih =>
    intro y k h
    cases k with
    | zero => simp [Cell.tracedSites]; positivity
    | succ k =>
      have h1 := ih (y+c) k fun m hm => h m (List.mem_cons_of_mem _ hm)
      have h2 := h c List.mem_cons_self
      rw [Cell.tracedSites,List.length_cons]
      rw [abs_le] at h1 h2 ⊢
      push_cast
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

lemma move_near (h : d.Allowed) : |d.move| ≤ 1 := by
  rw [abs_le]
  unfold Decision.Allowed at h
  split at h
  · rename_i z _
    rw [(Cell.cell_data z.2).2.1] at h
    revert h
    cases z.2 <;> simp <;> omega
  · rw [h]; simp

lemma reward_near (h : d.Allowed) : 0 ≤ d.reward ∧ d.reward ≤ 1 := by
  unfold Decision.Allowed at h
  unfold Decision.reward
  split at h
  · rename_i z he
    rw [(Cell.cell_data z.2).2.2 _ h]
    split <;> simp
  · simp

/-- The steps between the two outer layers at zero. -/
lemma zero_steps (hp : p.Valid X o) (hf : p.first = before 0) (hl : p.last = after 0)
    (hd : d ∈ p.steps) : d.post = between ∨ (d.post = after 0 ∧ d.tag = none) := by
  obtain ⟨-,h1,a,h2,h3⟩ := hp.2.2.2.2.1 d hd
  rw [hf] at h2
  rw [hl] at h1
  rcases h3 with ⟨t,e,ht,rfl,h4,-⟩ | ⟨_,_,_,h4,-⟩ | ⟨_,_,_,h4,h5⟩
  · exfalso
    rw [h4] at h1
    have t1 : 0 ≤ t := time_le h2
    have t2 : t ≤ 0 := time_le h1
    exact zero_step ht (le_antisymm t2 t1)
  · exact .inl h4
  · exact .inr ⟨h4,h5⟩

/-- At zero an option pays at most one and moves the site by at most two. -/
lemma zero_piece (hp : p.Valid X o) (hf : p.first = before 0) (hl : p.last = after 0) :
    p.reward ≤ 1 ∧ ∀ c, |p.site c - p.start| ≤ 2 := by
  have hs := fun d hd => zero_steps (d := d) hp hf hl hd
  have ha : ∀ d ∈ p.steps, d.Allowed := fun d hd => (hp.2.2.2.2.1 d hd).1
  have ho := hp.2.2.2.1
  have hn : p.steps.length ≤ 2 ∧ (p.steps.map Decision.reward).sum ≤ 1 := by
    revert hs ha ho
    rcases p.steps with _ | ⟨d,_ | ⟨e,_ | ⟨f,l⟩⟩⟩
    · intros; simp
    · intro _ ha _
      simpa using (reward_near (ha d (by simp))).2
    · intro hs ha ho
      have h1 : d.post < e.post := by simpa using ho
      have h2 : e.reward = 0 := by
        rcases hs e (by simp) with h | ⟨-,h⟩
        · rcases hs d (by simp) with h' | ⟨h',-⟩
          · rw [h,h'] at h1; exact absurd h1 (lt_irrefl _)
          · rw [h,h'] at h1; exact absurd (h1.trans between_after) (lt_irrefl _)
        · simp [Decision.reward,h]
      simpa [h2] using (reward_near (ha d (by simp))).2
    · intro hs ha ho
      exfalso
      simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at ho
      have h1 := ho.1.1
      have h2 := ho.2.1.1
      rcases hs d (by simp) with a1 | ⟨a1,-⟩ <;> rcases hs e (by simp) with a2 | ⟨a2,-⟩ <;>
        rcases hs f (by simp) with a3 | ⟨a3,-⟩ <;> rw [a1,a2] at h1 <;> rw [a2,a3] at h2 <;>
        first
        | exact absurd h1 (lt_irrefl _)
        | exact absurd h2 (lt_irrefl _)
        | exact absurd (h1.trans between_after) (lt_irrefl _)
        | exact absurd (h2.trans between_after) (lt_irrefl _)
  refine ⟨hn.2,fun c => ?_⟩
  refine (traced_near _ _ _ ?_).trans ?_
  · intro m hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    exact move_near (ha d hd)
  · rw [History.word,List.length_map]
    exact_mod_cast hn.1

/-- A path on one side of zero does not see the option. -/
lemma outer_ordinary {a c : Layer} (hp : p.Across X o a c) (h : c ≤ before 0 ∨ after 0 ≤ a) :
    p.Across X none a c := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,rfl,rfl⟩ := hp
  have hb : p.first ≠ between ∧ p.last ≠ between := by
    rcases h with h | h
    · exact ⟨((h3.trans h).trans_lt before_between).ne,(h.trans_lt before_between).ne⟩
    · exact ⟨(between_after.trans_le h).ne',(between_after.trans_le (h.trans h3)).ne'⟩
  have hc : ∀ {m : Layer}, IsLayer o m → m ≠ between → IsLayer none m := by
    rintro m (h | h | h) hm
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h.2 hm
  have hq : ∀ {i a b z}, p.first ≤ a → b ≤ p.last → Required X o i a b z →
      Required X none i a b z := by
    rintro i a b z ha hb' (h' | ⟨_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl,_⟩)
    · exact .inl h'
    · rcases h with h | h
      · exact absurd (hb'.trans h) (not_le.mpr before_between)
      · exact absurd (h.trans ha) (not_le.mpr (before_between.trans between_after))
    · rcases h with h | h
      · exact absurd (hb'.trans h) (not_le.mpr (before_between.trans between_after))
      · exact absurd (h.trans ha) (not_le.mpr between_after)
  refine ⟨⟨hc h1 hb.1,hc h2 hb.2,h3,h4,fun d hd => ?_,fun a b z ha hb' hr => ?_⟩,rfl,rfl⟩
  · obtain ⟨u1,u2,a,u3,u4⟩ := h5 d hd
    exact ⟨u1,u2,a,u3,hq u3 u2 u4⟩
  · refine h6 a b z ha hb' ?_
    rcases hr with h' | ⟨_,h',_⟩ | ⟨_,h',_⟩
    · exact .inl h'
    · cases h'
    · cases h'

end TetrominoDeposition.Exchange
