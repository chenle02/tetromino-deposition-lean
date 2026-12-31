/-
Le Chen. I11b, P:sh-bar-count A2. Attaining the optimum on a finite set of faces. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Approx
public import TetrominoDeposition.Shells.Free.WordTrim

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables
open Interior (certTimes certTimes_finite certTimes_mem)
open Transfers (decision_bounds)

universe u

variable {S : Scales} {e : Time} {v s a : ℝ} {z i j : ℤ} {n : Counts} {p : History}

/-- The first and last used launches may coincide. Keep the full word
of decisions, hence all bar payments, and save the drift outside. -/
lemma trim (hv : 0 ≤ v) (hp : Free.Between S a s z i j (Anchor.axis n) p) :
    ∃ q, Free.Between S a s z i j (Anchor.axis n) q ∧ Free.WordEnds a q ∧
      centred v p ≤ centred v q := by
  by_cases he : p.steps = []
  · let q := idle (before a) (before a) p.start
    have hq := identity_valid (Anchor.axis n) (before_layer none a) p.start
    have hfin : p.finish = p.start := by
      simp [History.finish,History.site,History.word,he,Cell.tracedSites]
    have hpay : pay p = pay q := by
      rw [pay,Bar.historyReward,he]
      rfl
    have htime : 0 ≤ p.duration := sub_nonneg.mpr (Prod.Lex.monotone_fst _ _ hp.1.2.2.1)
    refine ⟨q,⟨hq.1.1,le_rfl,hp.2.1.trans (hp.1.2.2.1.trans hp.2.2.1),
      hp.2.2.2.1,?_⟩,.inl ⟨rfl,rfl⟩,?_⟩
    · change p.start ∈ Free.bin S s z j
      rw [← hfin]
      exact hp.2.2.2.2
    · have hq0 : q.duration = 0 := sub_self _
      unfold centred Upright.cost
      rw [hpay,hq0,mul_zero]
      linarith only [mul_nonneg hv htime]
  have hf := certTimes_finite p
  have hh : hf.toFinset.Nonempty := by
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ he
    exact ⟨_,hf.mem_toFinset.mpr (certTimes_mem hd)⟩
  let l := hf.toFinset.min' hh
  let r := hf.toFinset.max' hh
  have hl : l ∈ certTimes p := hf.mem_toFinset.mp (Finset.min'_mem _ hh)
  have hr : r ∈ certTimes p := hf.mem_toFinset.mp (Finset.max'_mem _ hh)
  have bounds (t) (ht : t ∈ certTimes p) : l ≤ t ∧ t ≤ r :=
    ⟨Finset.min'_le _ _ (hf.mem_toFinset.mpr ht),Finset.le_max' _ _ (hf.mem_toFinset.mpr ht)⟩
  have h₁ := (decision_bounds hp.1 hl).1
  have h₂ := (decision_bounds hp.1 hr).2
  have hw : p.Within (before l) (after r) :=
    ⟨h₁,(Selected.before_mono (bounds r hr).1).trans (CuttingPlanarity.pre_lt_post r).le,h₂⟩
  have hd (d) (hd : d ∈ p.steps) : before l < d.post ∧ d.post ≤ after r := by
    obtain ⟨_,_,_,_,hreq⟩ := hp.1.2.2.2.2.1 d hd
    obtain ⟨t,_,_,_,ht,_⟩ := Diameter.splice_required.mp hreq
    have hb := bounds t ⟨d,hd,congrArg time ht⟩
    rw [ht]
    exact ⟨(Selected.before_mono hb.1).trans_lt (CuttingPlanarity.pre_lt_post t),
      Selected.after_mono hb.2⟩
  obtain ⟨q,hq,hsteps,hstart,hend,_,hdur⟩ :=
    Free.word_restrict (CuttingPlanarity.cutting _) hp.1 (.inl rfl) (.inr (.inl rfl)) hw hd
  have ht : certTimes q = certTimes p := by rw [certTimes,certTimes,hsteps]
  have hpay : pay q = pay p := by rw [pay,Bar.historyReward,hsteps]; rfl
  refine ⟨q,⟨hq.1,(hp.2.1.trans h₁).trans_eq hq.2.1.symm,
    hq.2.2.trans_le (h₂.trans hp.2.2.1),hstart.symm ▸ hp.2.2.2.1,hend.symm ▸ hp.2.2.2.2⟩,
    .inr ⟨l,r,ht.symm ▸ hl,ht.symm ▸ hr,hq.2⟩,?_⟩
  unfold centred Upright.cost
  rw [hpay]
  linarith only [mul_le_mul_of_nonneg_left hdur hv]

/-- Every possible extremal launch belongs to a path across the whole
closed slab from the same finite starting bin. -/
lemma finite_trimmed (hp : UprightPaths.{u}) (hs : 0 < s) (hn : good n) :
    {p | FreeSegment S e s z i j n p ∧ Free.WordEnds (-((e:ℝ)+s)) p}.Finite := by
  let a := -((e:ℝ)+s)
  let P (c d : Layer) := {q : History | path n c d q ∧ Anchor.Span c d ∧
    q.start ∈ Free.bin S s z i}
  have hP (c d : Layer) : (P c d).Finite := by
    by_cases h : Anchor.Span c d
    · have hi : (Free.bin S s z i).Finite := Set.finite_Ico _ _
      refine (hi.biUnion fun x _ => ((hp.geometry.2 n hn).2 c d h).1 x).subset ?_
      exact fun q hq => mem_iUnion₂.mpr ⟨_,hq.2.2,hq.1,rfl⟩
    · exact Set.finite_empty.subset fun _ hq => (h hq.2.1).elim
  let T := ⋃ q ∈ P (before a) (after (a+s)), certTimes q
  have hT : T.Finite := (hP _ _).biUnion fun q _ => certTimes_finite q
  have hspan : Anchor.Span (before a) (after (a+s)) := by
    refine ⟨.inl rfl,.inr (.inl rfl),Prod.Lex.toLex_le_toLex.mpr
      (.inl (lt_add_of_pos_right a hs)),?_⟩
    rw [show a+s = -(e:ℝ) by unfold a; ring]
    exact Anchor.post_zero e
  have ht {p : History} (h : FreeSegment S e s z i j n p) : certTimes p ⊆ T := by
    have h₀ := segment_iff.mp h
    obtain ⟨q,hq,hstart,_,_,he⟩ := Free.word_pad (Anchor.axis_regular hn.1) h₀.1
      h₀.2.1 h₀.2.2.1 (lt_add_of_pos_right a hs)
    rintro _ ⟨d,hd,rfl⟩
    rw [padded_steps h₀.1 hq h₀.2.1 h₀.2.2.1 he] at hd
    exact mem_iUnion₂.mpr ⟨q,⟨hq,hspan,hstart.symm ▸ h.2.2.1⟩,
      d,(List.mem_filter.mp hd).1,rfl⟩
  refine ((hP (before a) (before a)).union (hT.biUnion fun l _ =>
    hT.biUnion fun r _ => hP (before l) (after r))).subset ?_
  have place {p : History} (h : FreeSegment S e s z i j n p) {c d : Layer}
      (he : p.first = c ∧ p.last = d) : p ∈ P c d := by
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨h.1,h.2.1.1,h.2.2.1⟩
  rintro p ⟨h,he|⟨l,r,hl,hr,he⟩⟩
  · exact .inl (place h he)
  · exact .inr (mem_iUnion₂.mpr ⟨l,ht h hl,mem_iUnion₂.mpr ⟨r,ht h hr,place h he⟩⟩)

end TetrominoDeposition.Sh.Upright.A2
