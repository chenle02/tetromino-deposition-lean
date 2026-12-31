/- Le Chen. Insert a stay between two untouched pieces. -/
module

public import TetrominoDeposition.Sh.Anchor.Instant

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

lemma cut_path (hp : path n a b p) (hc : IsLayer none c) (hi : c ∈ Icc a b) :
    path n a c (p.restrict a c) ∧ path n c b (p.restrict c b) ∧
      (p.restrict a c).finish = p.site c ∧ (p.restrict a c).start = p.start ∧
      (p.restrict c b).finish = p.finish := by
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hb : IsLayer none b := hp.2.2 ▸ hp.1.2.1
  have ho := hp.1.2.2.2.1
  refine ⟨restrict_across hp.1 ha hc ⟨hp.2.1.le,hi.1,hi.2.trans_eq hp.2.2.symm⟩,
    restrict_across hp.1 hc hb ⟨hp.2.1.trans_le hi.1,hi.2,hp.2.2.symm.le⟩,
    site_piece ho ⟨hi.1,le_rfl⟩,?_,?_⟩
  · change p.site a = p.start
    rw [← hp.2.1,site_initial hp.1]
  · exact (site_piece ho (show b ∈ Icc c b from ⟨hi.2,le_rfl⟩)).trans (congrArg p.site hp.2.2.symm)

lemma glue (hp : path n a c p) (hq : path n c b q) (he : p.finish = q.start) :
    path n a b (p.join q) ∧ (p.join q).finish = q.finish ∧
      (∀ x, x ≤ c → (p.join q).site x = p.site x) ∧
      ∀ x, c ≤ x → (p.join q).site x = q.site x := by
  have h := hp.2.2.trans hq.2.1.symm
  refine ⟨⟨(join_across hp.1 hq.1 h he).1,hp.2.1,hq.2.2⟩,
    join_right hp.1 hq.1 h he hq.1.2.2.1,fun _ hle => join_left hp.1 hq.1 h
      (hle.trans_eq hp.2.2.symm),fun _ hle => join_right hp.1 hq.1 h he (hq.2.1.trans_le hle)⟩

private lemma stay {t : Time} (hn : regular n) (i : ℤ) :
    ∃ q, path n (pre t) (post t) q ∧ q.start = i ∧ q.finish = i ∧
      pay q = if ring n i t then 1 else 0 := by
  have h : (i,if ring n i t then (1 : ℝ) else 0) ∈
      {w | ∃ p, path n (pre t) (post t) p ∧ p.start = i ∧ w = (p.finish,pay p)} := by
    rw [instant hn]
    split <;> simp
  obtain ⟨q,hq,hs,he⟩ := h
  exact ⟨q,hq,hs,(congrArg Prod.fst he.symm),(congrArg Prod.snd he.symm)⟩

theorem insertStay : InsertStay := by
  intro n m hn hm i t hf hi a b hab ha hb p hp
  have ht := pre_le_post t
  have hlt : ¬ post t ≤ pre t := (pre_lt_post _).not_ge
  have hc : IsLayer none (pre t) := pre_layer none (-(t : ℝ))
  have hd : IsLayer none (post t) := post_layer none (-(t : ℝ))
  let l := p.restrict a (pre t)
  let r := p.restrict (post t) b
  obtain ⟨hl,hs,he,_,_⟩ := cut_path hp hc ⟨ha,ht.trans hb⟩
  obtain ⟨_,hr,_⟩ := cut_path hp hd ⟨ha.trans ht,hb⟩
  have hl' : path m a (pre t) l := by
    apply transfer hn.1 hm.1 ⟨hab.1,hc,ha,ht.trans (post_zero _)⟩ hl
    intro u _ hu
    have ne : u ≠ t := fun h => hlt (h ▸ hu)
    simp only [hi,ne,and_false,or_false]
  have hr' : path m (post t) b r := by
    apply transfer hn.1 hm.1 ⟨hd,hab.2.1,hb,hab.2.2.2⟩ hr
    intro u hu _
    have ne : u ≠ t := fun h => hlt (h ▸ hu)
    simp only [hi,ne,and_false,or_false]
  obtain ⟨v,hv,hs',hv',_⟩ := cut_path hs hd ⟨ht,hb⟩
  have hno := instant_only hn.1 v
  rw [ite_eq_right (hf _)] at hno
  have ee : p.site (post t) = p.site (pre t) := by
    have e := site_piece hp.1.2.2.2.1 (show post t ∈ Icc (pre t) b from ⟨ht,hb⟩)
    exact e.symm.trans (hs'.symm.trans (hno.1.trans hv'))
  have payeq : pay p = pay l + pay r := by
    rw [pay_split hp (on_path hp hc ⟨ha,ht.trans hb⟩),
      pay_split hs (on_path hs hd ⟨ht,hb⟩),hno.2,zero_add]
    have eq : (p.restrict (pre t) b).restrict (post t) b = r := by
      unfold r
      simp only [History.restrict,List.filter_filter]
      congr 1
      · exact site_piece hp.1.2.2.2.1 ⟨ht,hb⟩
      · apply List.filter_congr
        intro d _
        simp
        grind
    rw [eq]
  obtain ⟨w,hw,hws,hwf,hwp⟩ := stay (t := t) hm.1 (p.site (pre t))
  obtain ⟨hu,huf,ul,ur⟩ := glue hl' hw (he.trans hws.symm)
  obtain ⟨hq,_,ql,qr⟩ := glue hu hr' (huf.trans (hwf.trans ee.symm))
  refine ⟨_,hq,?_,?_⟩
  · intro x hx
    have hx' : x ∈ Icc a b := by rw [← hp.2.1,← hp.2.2]; exact hx.2
    rcases le_or_gt x (pre t) with hx₁|hx₁
    · rw [ql x (hx₁.trans ht),ul x hx₁]
      exact site_piece hp.1.2.2.2.1 ⟨hx'.1,hx₁⟩
    · have htt : t ≠ 0 := by
        have h := (hi i t).mpr (.inr ⟨rfl,rfl⟩)
        exact h.1.ne'
      have hx₂ := ordinary_adjacent (neg_ne_zero.mpr (NNReal.coe_ne_zero.mpr htt)) hx.1 hx₁
      rw [qr x hx₂]
      exact site_piece hp.1.2.2.2.1 ⟨hx₂,hx'.2⟩
  · rw [pay_join,pay_join,hwp,payeq]
    simp only [hi,hf, false_or,and_true]
    exact add_right_comm _ _ _

end TetrominoDeposition.Sh.Anchor
