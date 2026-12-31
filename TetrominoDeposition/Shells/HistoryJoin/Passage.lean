/-
Le Chen. A forward connection as a history, with either layer at each end. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.HistoryJoinTarget
public import TetrominoDeposition.Shells.PassageAgreement.Backward
public import TetrominoDeposition.Shells.CuttingPlanarity.Join

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.HistoryJoin

open Graphical PassageAgreement

variable {n : Counts} {b : Cell.Bits} {s r : Time} {i y q : ℤ} {cs : List ℤ}

lemma required_only (u : Cell.RecordZ) (hn : regular n) {x z : Layer} {g : Option Cell.Tag}
    (hx : pre s ≤ x) (hz : z ≤ post s) (h : Required (axis n b u) none i x z g) :
    ring n i s ∧ x = pre s ∧ z = post s ∧ g = some (i,colour n b i s) := by
  simp only [Required,reduceCtorEq,false_and,exists_false,or_false] at h
  obtain ⟨t,e,hL,rfl,rfl,rfl⟩ := h
  have h₁ : -(s:ℝ) ≤ t := by
    rcases Prod.Lex.toLex_le_toLex.mp hx with h|h
    · exact h.le
    · exact h.1.le
  have h₂ : t ≤ -(s:ℝ) := by
    rcases Prod.Lex.toLex_le_toLex.mp hz with h|h
    · exact h.le
    · exact h.1.le
  obtain rfl := le_antisymm h₂ h₁
  obtain ⟨hr,he⟩ := (launch_iff hn e).mp hL
  exact ⟨hr,rfl,rfl,by rw [he]⟩

/-- The optional launch at the last time. -/
lemma last_launch (hn : regular n) (u : Cell.RecordZ)
    (h : Route n (Cell.marks b) s i {s} cs y q) :
    ∃ p : History, p.Across (axis n b u) none (pre s) (post s) ∧
      p.start = i ∧ p.finish = y ∧ p.reward = q := by
  cases h with
  | stop none =>
    refine ⟨⟨pre s,post s,i,[]⟩,⟨⟨pre_layer s,post_layer s,(pre_lt_post s).le,
      List.Pairwise.nil,by simp,?_⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
    intro x z g hx hz hq
    exact absurd (Cell.cover_iff.mpr (required_only u hn hx hz hq).1) (none s rfl)
  | @step _ _ t j g c rest _ z ht fire hit _ read tail =>
    obtain rfl : t = s := ht
    obtain ⟨hfire,rfl⟩ := fire
    rw [Cell.marks,(Cell.cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
    subst j
    cases tail with
    | step hu => exact absurd hu.1 (not_lt.mpr hu.2.le)
    | stop _ =>
      let d := action n b i t c
      have hs : (⟨pre t,post t,i,[d]⟩ : History).site (pre t) = i := by
        simp [History.site,History.word,d,action,(pre_lt_post t).not_ge,Cell.tracedSites]
      refine ⟨⟨pre t,post t,i,[d]⟩,⟨⟨pre_layer t,post_layer t,(pre_lt_post t).le,
        List.pairwise_singleton _ _,?_,?_⟩,rfl,rfl⟩,rfl,?_,?_⟩
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        refine ⟨read,le_rfl,pre t,le_rfl,?_⟩
        rw [hs]
        exact required_at hn hfire
      · intro x z g hx hz hq
        obtain ⟨_,_,hz',hg⟩ := required_only u hn hx hz hq
        refine ⟨d,List.mem_singleton_self d,hz'.symm,?_⟩
        rw [hg]
        have hx' := (required_only u hn hx hz hq).2.1
        rw [hx',hs]; rfl
      · simp [History.finish,History.site,History.word,d,action,Cell.tracedSites]
      · simp [History.reward,Decision.reward,d,action,tagAt,Cell.marks]

/-- All choices of the two end layers at once. -/
lemma of_joined (hn : regular n) (u : Cell.RecordZ) {v K : ℝ} {x : ℤ} (hsr : s < r)
    (h : Ring.Join.Joined n b v s r x y K) {a c : Layer} (ha : IsLayer none a)
    (hc : IsLayer none c) (hta : time a = -(r:ℝ)) (htc : time c = -(s:ℝ)) :
    Connected (axis n b u) v a c x y K := by
  let w : Set Time := {t | s ≤ t ∧ t ≤ r ∧ (t = r → a = pre r) ∧ (t = s → c = post s)}
  obtain ⟨q,V,⟨z,q₁,q₂,U,W,⟨cs,h₁,_⟩,⟨ds,h₂,_⟩,rfl,-⟩,hK⟩ := h w
    (fun t ht => ⟨ht.1.le,ht.2.le,fun e => absurd e ht.2.ne,fun e => absurd e ht.1.ne'⟩)
    (fun t ht => ⟨ht.1,ht.2.1⟩)
  have ha' : a = pre r ∨ a = post r := by
    rcases ha with e|e|e
    · left; rw [e,hta]
    · right; rw [e,hta]
    · exact absurd rfl e.1
  have hc' : c = pre s ∨ c = post s := by
    rcases hc with e|e|e
    · left; rw [e,htc]
    · right; rw [e,htc]
    · exact absurd rfl e.1
  have hne : post r ≠ pre r := (pre_lt_post r).ne'
  have hw : w ∩ Ioi s = window a s := by
    ext t
    rcases ha' with rfl|rfl
    · rw [window_pre]
      exact ⟨fun h => ⟨h.2,h.1.2.1⟩,fun h => ⟨⟨h.1.le,h.2,fun _ => rfl,
        fun e => absurd e h.1.ne'⟩,h.1⟩⟩
    · rw [window_post]
      exact ⟨fun h => ⟨h.2,h.1.2.1.lt_of_ne fun e => hne (h.1.2.2.1 e)⟩,
        fun h => ⟨⟨h.1.le,h.2.le,fun e => absurd e h.2.ne,fun e => absurd e h.1.ne'⟩,h.1⟩⟩
  have hle : a ≤ pre s := by
    rcases ha' with rfl|rfl
    · exact pre_le_pre.mpr hsr.le
    · exact post_le_pre.mpr hsr
  rw [hw] at h₁
  obtain ⟨l,hv,_,hf,hq⟩ := of_route hn u ha hle h₁
  have hcost : ∀ p : History, p.first = a → p.last = c → p.reward = q₁+q₂ → p.cost v ≤ K := by
    intro p e₁ e₂ e₃
    rw [History.cost,History.duration,e₁,e₂,e₃,hta,htc]
    refine le_trans (le_of_eq ?_) hK
    ring
  rcases hc' with rfl|rfl
  · have he : w ∩ {s} = ∅ := by
      ext t
      simp only [mem_inter_iff,mem_singleton_iff,mem_empty_iff_false,iff_false]
      rintro ⟨h,e⟩
      exact (pre_lt_post s).ne (h.2.2.2 e)
    rw [he] at h₂
    cases h₂ with
    | step hu => exact absurd hu (notMem_empty _)
    | stop _ =>
      exact ⟨path a s x l,⟨hv,rfl,rfl⟩,rfl,hf,hcost _ rfl rfl (by rw [hq,add_zero])⟩
  · have he : w ∩ {s} = {s} := by
      ext t
      simp only [mem_inter_iff,mem_singleton_iff,and_iff_right_iff_imp]
      rintro rfl
      exact ⟨le_rfl,hsr.le,fun e => absurd e hsr.ne,fun _ => rfl⟩
    rw [he] at h₂
    obtain ⟨p,⟨hp,hp₁,hp₂⟩,hp₃,hp₄,hp₅⟩ := last_launch hn u h₂
    obtain ⟨hj,hj₁,hj₂⟩ := CuttingPlanarity.join_across hv hp hp₁.symm (hf.trans hp₃.symm)
    refine ⟨(path a s x l).join p,⟨hj,hj₁,hj₂.trans hp₂⟩,rfl,?_,hcost _ rfl hp₂ ?_⟩
    · exact (CuttingPlanarity.join_right hv hp hp₁.symm (hf.trans hp₃.symm) hp.2.2.1).trans hp₄
    · rw [History.reward,History.join,List.map_append,List.sum_append]
      exact congrArg₂ (· + ·) hq hp₅

end TetrominoDeposition.Shells.HistoryJoin
