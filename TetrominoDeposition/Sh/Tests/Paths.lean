/-
Le Chen. Chapter 20. Maxima on a deterministic window and the cut of every flat
winner.
-/
module

public import TetrominoDeposition.Sh.AnchorTestsTarget
import TetrominoDeposition.Shells.CuttingPlanarity.Join
import TetrominoDeposition.Shells.CuttingPlanarity.Restrict

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical Shells Anchor CuttingPlanarity

variable {n : Counts} {s t : Time} {i : ℤ} {p q : History} {a b c : Layer}

/-- The backward search from t encounters the cut s before the end at zero. -/
lemma pre_antitone : Antitone pre := by
  intro s t h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg h))

/-- Match the U2 affine maximum to the square histories on (s,t].
The spatial correction uses the physical input minus the fixed output. -/
lemma straight_max (ha : PathAgreement) (hm : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (i : ℤ) (u : ℝ) :
    IsGreatest {v : ℝ | ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧
      v = pay p + u * ((p.finish : ℝ) - i)}
      (score 1 n full i ⟨(s,t),hst⟩ .output u) := by
  have e := (hs 1 ⟨zero_le_one,le_rfl⟩ n hn full i ⟨(s,t),hst⟩ u).1
  rw [← e]
  have h := (((hm 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).2 s t hst i).2.2.2
  specialize h (fun x => u * x)
  constructor
  · obtain ⟨x,v,cs,hcs,he⟩ := h.1
    obtain ⟨p,hp,hi,hx,_,hv⟩ := ((ha n hn).2 s t hst i x).1 cs v |>.mp hcs
    refine ⟨p,hp,hi,?_⟩
    change run 1 n full s (fun x => u * x) t i - u * i = _
    rw [he, hx, hv]
    ring
  · rintro _ ⟨p,hp,hi,rfl⟩
    have hf := ((ha n hn).2 s t hst i p.finish).1 p.word (pay p) |>.mpr
      ⟨p,hp,hi,rfl,rfl,rfl⟩
    have hle := h.2 (show u * (p.finish : ℝ) + pay p ∈
        {a | ∃ x v cs, moves 1 n full s i (Ioc s t) cs x v ∧ a = u * x + v} from
      ⟨p.finish,pay p,p.word,hf,rfl⟩)
    change _ ≤ run 1 n full s (fun x => u * x) t i - u * i
    linarith

lemma flat_max (ha : PathAgreement) (hm : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (i : ℤ) :
    IsGreatest {v : ℝ | ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧ v = pay p}
      (score 1 n full i ⟨(s,t),hst⟩ .output 0) := by
  simpa only [zero_mul,add_zero] using straight_max ha hm hs hn hst i 0

/-- Each decision changes the site by at most one, and pays one even on a stay. -/
lemma distance_le_pay (ha : PathAgreement) (hw : WordLaw)
    (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre s) p) :
    |(p.finish : ℝ) - p.start| ≤ pay p := by
  have hm := ((ha n hn).2 s t hst p.start p.finish).1 p.word (pay p) |>.mpr
    ⟨p,hp,rfl,rfl,rfl,rfl⟩
  have h := ((hw 1 ⟨zero_le_one,le_rfl⟩).2 _ _ _ _ _ _ _ _ hm).2.1
  simp only [History.word,List.length_map] at h
  unfold pay
  exact_mod_cast h

lemma concatenate (hp : path n a b p) (hq : path n b c q) (he : p.finish = q.start) :
    path n a c (p.join q) ∧ (p.join q).finish = q.finish ∧
      pay (p.join q) = pay p + pay q := by
  have h := hp.2.2.trans hq.2.1.symm
  exact ⟨⟨(join_across hp.1 hq.1 h he).1,hp.2.1,hq.2.2⟩,
    join_right hp.1 hq.1 h he hq.1.2.2.1, by simp [pay,History.join]⟩

lemma confined_join {J : Set ℤ} (hp : path n a b p) (hq : path n b c q)
    (he : p.finish = q.start) (hl : p.Confined none J) (hr : q.Confined none J) :
    (p.join q).Confined none J := by
  have h := hp.2.2.trans hq.2.1.symm
  intro d hd
  rcases le_total d p.last with hle | hge
  · rw [join_left hp.1 hq.1 h hle]
    exact hl d ⟨hd.1,hd.2.1,hle⟩
  · have hh := h.symm.trans_le hge
    rw [join_right hp.1 hq.1 h he hh]
    exact hr d ⟨hd.1,hh,hd.2.2⟩

/-- Any prefix can be continued with an optimum from its last site. -/
lemma pay_add_free_le (ha : PathAgreement) (hm : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hp : path n (pre t) (pre s) p) :
    pay p + free n s p.finish ≤ free n t p.start := by
  obtain ⟨q,hq,hx,hv⟩ := (flat_max ha hm hs hn (bot_le : (0 : Time) ≤ s) p.finish).1
  obtain ⟨hj,_,e⟩ := concatenate hp hq hx.symm
  exact (flat_max ha hm hs hn (bot_le : (0 : Time) ≤ t) p.start).2
    ⟨p.join q,hj,rfl,by rw [e]; exact congrArg (pay p + ·) hv⟩

/-- Split a winner at any physical cut s, retaining its actual position and
paid prefix. Ties between distinct paths require no selection. -/
lemma winner_cut (ha : PathAgreement) (hm : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre 0) p)
    (hi : p.start = i) (hwin : pay p = free n t i) :
    let q := p.restrict (pre t) (pre s)
    path n (pre t) (pre s) q ∧ q.start = i ∧ q.finish = p.site (pre s) ∧
      pay q + free n s (p.site (pre s)) = free n t i := by
  let q := p.restrict (pre t) (pre s)
  let r := p.restrict (pre s) (pre 0)
  have h₁ := pre_antitone hst
  have h₂ := pre_antitone (bot_le : (0 : Time) ≤ s)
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
    exact pay_add_free_le ha hm hs hn hq
  · have he : q.join r = p := by
      simpa only [hp.2.1,hp.2.2] using join_split hp.1 (pre s)
    have hadd := (concatenate hq hr hend).2.2
    rw [he,hwin] at hadd
    have hle : pay r ≤ free n s (p.site (pre s)) :=
      (flat_max ha hm hs hn (bot_le : (0 : Time) ≤ s) _).2 ⟨r,hr,rfl,rfl⟩
    exact hadd.trans_le (add_le_add_right hle _)

end TetrominoDeposition.Sh.AnchorTest
