/-
Le Chen. T:sh-order, I5, BarSegment. Path cuts and concatenation at the reward 3/4. Book,
Chapter 20. Adapted from Sh/Tests/Paths.lean.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.LocalTests
import TetrominoDeposition.Sh.Tests.Paths
import TetrominoDeposition.Sh.UprightPathsProofWindow
import TetrominoDeposition.Sh.Words
import TetrominoDeposition.Shells.CuttingPlanarity.Join
import TetrominoDeposition.Shells.CuttingPlanarity.Restrict

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.BarTest.Segment

open Graphical Shells Anchor CuttingPlanarity

variable {n : Counts} {s t : Time} {i : ℤ} {p q : History} {a b c : Layer}

/-- The affine maximum over the bar histories on (s,t]. -/
lemma straight_max (hn : good n) (hst : s ≤ t) (i : ℤ) (u : ℝ) :
    IsGreatest {v : ℝ | ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧
      v = Upright.pay p + u * ((p.finish : ℝ) - i)}
      (score (3/4) n full i ⟨(s,t),hst⟩ .output u) := by
  have h := ((PathProof.agreement n hn).2 s t hst i).2.2 u
  constructor
  · obtain ⟨p,hp,hi,he⟩ := h.1
    exact ⟨p,hp,hi,by rw [← he,tilted,hi]⟩
  · rintro _ ⟨p,hp,hi,rfl⟩
    exact h.2 ⟨p,hp,hi,by rw [tilted,hi]⟩

lemma flat_max (hn : good n) (hst : s ≤ t) (i : ℤ) :
    IsGreatest {v : ℝ | ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧ v = Upright.pay p}
      (score (3/4) n full i ⟨(s,t),hst⟩ .output 0) := by
  simpa only [zero_mul,add_zero] using straight_max hn hst i 0

/-- Each decision changes the site by at most one and pays at least 3/4. -/
lemma distance_le_pay (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre s) p) :
    3/4 * |(p.finish : ℝ) - p.start| ≤ Upright.pay p := by
  have hm := (PathProof.moves_iff hn hst).mpr ⟨p,hp,rfl,rfl,rfl,rfl⟩
  have h := ((wordLaw (3/4) ⟨by norm_num,by norm_num⟩).2 _ _ _ _ _ _ _ _ hm).2
  have hd : |(p.finish : ℝ) - p.start| ≤ (p.word.length : ℝ) := by exact_mod_cast h.1
  linarith [h.2.1]

lemma concatenate (hp : path n a b p) (hq : path n b c q) (he : p.finish = q.start) :
    path n a c (p.join q) ∧ (p.join q).finish = q.finish ∧
      Upright.pay (p.join q) = Upright.pay p + Upright.pay q := by
  have h := hp.2.2.trans hq.2.1.symm
  exact ⟨⟨(join_across hp.1 hq.1 h he).1,hp.2.1,hq.2.2⟩,
    join_right hp.1 hq.1 h he hq.1.2.2.1, PathProof.pay_join p q⟩

/-- Any prefix can be continued with an optimum from its last site. -/
lemma pay_add_free_le (hn : good n) (hp : path n (pre t) (pre s) p) :
    Upright.pay p + free n s p.finish ≤ free n t p.start := by
  obtain ⟨q,hq,hx,hv⟩ := (flat_max hn (bot_le : (0 : Time) ≤ s) p.finish).1
  obtain ⟨hj,_,e⟩ := concatenate hp hq hx.symm
  exact (flat_max hn (bot_le : (0 : Time) ≤ t) p.start).2
    ⟨p.join q,hj,rfl,by rw [e]; exact congrArg (Upright.pay p + ·) hv⟩

/-- Split a winner at any physical cut s, retaining its actual position and
paid prefix. Ties between distinct paths require no selection. -/
lemma winner_cut (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre 0) p)
    (hi : p.start = i) (hwin : Upright.pay p = free n t i) :
    let q := p.restrict (pre t) (pre s)
    path n (pre t) (pre s) q ∧ q.start = i ∧ q.finish = p.site (pre s) ∧
      Upright.pay q + free n s (p.site (pre s)) = free n t i := by
  let q := p.restrict (pre t) (pre s)
  let r := p.restrict (pre s) (pre 0)
  have h₁ := AnchorTest.pre_antitone hst
  have h₂ := AnchorTest.pre_antitone (bot_le : (0 : Time) ≤ s)
  have hq : path n (pre t) (pre s) q := restrict_across hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.le,h₁,h₂.trans_eq hp.2.2.symm⟩
  have hr : path n (pre s) (pre 0) r := restrict_across hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.trans_le h₁,h₂,hp.2.2.symm.le⟩
  have hstart : q.start = i := by
    change p.site (pre t) = i
    rw [← hp.2.1,site_initial hp.1,hi]
  have hend : q.finish = p.site (pre s) := site_piece hp.1.2.2.2.1 ⟨h₁,le_rfl⟩
  refine ⟨hq,hstart,hend,le_antisymm ?_ ?_⟩
  · rw [← hend,← hstart]
    exact pay_add_free_le hn hq
  · have he : q.join r = p := by
      simpa only [hp.2.1,hp.2.2] using join_split hp.1 (pre s)
    have hadd := (concatenate hq hr hend).2.2
    rw [he,hwin] at hadd
    have hle : Upright.pay r ≤ free n s (p.site (pre s)) :=
      (flat_max hn (bot_le : (0 : Time) ≤ s) _).2 ⟨r,hr,rfl,rfl⟩
    exact hadd.trans_le (add_le_add_right hle _)

end TetrominoDeposition.Sh.Upright.BarTest.Segment
