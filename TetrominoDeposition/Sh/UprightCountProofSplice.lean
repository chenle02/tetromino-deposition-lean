/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Additive payment at both cuts and replay
through one extra stay. Adapted from Shells.Diameter.{SpliceCut,SpliceStay} and
Shells.Selected.{StayPositions,StayInsert}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofPad
public import TetrominoDeposition.Shells.Selected.StayInsert

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Diameter
open Selected (joined_sites layer_dichotomy)

variable {X Y : AxisZ} {p q w : History} {a b c d : Layer} {t : ℝ} {z : Tag}

lemma pay_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    pay p = pay (p.restrict p.first a) + pay (p.restrict a p.last) := by
  rw [← pay_join,h.2.1 p none hp a ha]

lemma pay_nested (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    pay ((p.restrict a b).restrict c d) = pay (p.restrict c d) := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [pay,Bar.historyReward,he]

lemma pay_three (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    pay p = pay (p.restrict p.first a) + pay (p.restrict a b) +
      pay (p.restrict b p.last) := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := pay_cut h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  change pay (p.restrict p.first b) =
    pay ((p.restrict p.first b).restrict p.first a) +
    pay ((p.restrict p.first b).restrict a b) at he
  rw [pay_nested p le_rfl hab,pay_nested p hl le_rfl] at he
  rw [pay_cut h hp (show p.On none b from ⟨hb,hl.trans hab,hr⟩),he]

lemma quiet_payment (hquiet : ∀ u, ¬ Launch X t u)
    (hp : p.Across X none (before t) (after t)) :
    p.finish = p.start ∧ pay p = 0 := by
  have he : p.steps = [] := by
    cases he : p.steps with
    | nil => rfl
    | cons d ds =>
      obtain ⟨_,hb,c,hc,hr⟩ := hp.1.2.2.2.2.1 d (by rw [he]; exact List.mem_cons_self)
      obtain ⟨s,e,hs,rfl,he',_⟩ := splice_required.mp hr
      have hst := splice_instant_eq (hp.2.1.symm.trans_le hc)
        (he'.symm.trans_le (hb.trans_eq hp.2.2))
      exact (hquiet _ (hst ▸ hs)).elim
  simp [History.finish,History.site,History.word,pay,Bar.historyReward,he,Cell.tracedSites]

lemma join_outside {t : ℝ} (h : Cutting X)
    (hp : p.Across X none a (before t)) (hw : w.Across X none (before t) (after t))
    (hq : q.Across X none (after t) b) (h₁ : p.finish = w.start) (h₂ : w.finish = q.start) :
    ∃ r : History, r.Across X none a b ∧ r.start = p.start ∧ r.finish = q.finish ∧
      pay r = pay p + pay w + pay q ∧
      ∀ c ∈ Icc a b, IsLayer none c →
        (c ≤ before t → r.site c = p.site c) ∧ (after t ≤ c → r.site c = q.site c) := by
  obtain ⟨hk,hf⟩ := splice_two h hp hw h₁
  obtain ⟨hr,hg⟩ := splice_two h hk hq (hf.trans h₂)
  obtain ⟨hl,hu⟩ := joined_sites h hk hq (hf.trans h₂)
  refine ⟨_,hr,rfl,hg,by rw [pay_join,pay_join],?_⟩
  intro c hc _
  exact ⟨fun ha => (hl c ⟨hc.1,ha.trans (splice_before_lt_after t).le⟩).trans
    ((joined_sites h hp hw h₁).1 c ⟨hc.1,ha⟩),fun hb => hu c ⟨hb,hc.2⟩⟩

lemma add_stay (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    (hp : p.Across X none a b) :
    ∃ q : History, q.Across Y none a b ∧ q.start = p.start ∧ q.finish = p.finish ∧
      pay p ≤ pay q ∧ ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c := by
  by_cases hh : a ≤ before t ∧ after t ≤ b ∧ p.site (before t) = z.1
  · obtain ⟨ha,hb,he⟩ := hh
    have hl : IsLayer none (before t) := .inl rfl
    have hr : IsLayer none (after t) := .inr (.inl rfl)
    have ht := splice_before_lt_after t
    have hw : p.Within (before t) (after t) :=
      ⟨hp.2.1.trans_le ha,ht.le,hb.trans_eq hp.2.2.symm⟩
    obtain ⟨h₁,hu,hv,h₂,hu',hv'⟩ := splice_outer h hp hl hr hw
    obtain ⟨hm,hs,hf⟩ := splice_restrict h hp.1 hl hr hw
    obtain ⟨he',hq⟩ := quiet_payment hquiet hm
    have hy := splice_unaffected hnew h₁ (fun _ hbad => (ht.not_ge hbad).elim)
    have hy' := splice_unaffected hnew h₂ (fun hbad _ => (ht.not_ge hbad).elim)
    have hon : ∀ u, Launch Y t u ↔ u = z := by
      intro u
      simp only [hnew,hquiet u,false_or,eq_self,true_and]
    obtain ⟨hs',hf',_⟩ := splice_stay hon
    have hfinish := hf.symm.trans (he'.trans (hs.trans he))
    obtain ⟨q,hq',hi,hj,hreward,hex⟩ := join_outside h' hy hs' hy'
      (hv.trans he) (hf'.trans (hfinish.symm.trans hu'.symm))
    refine ⟨q,hq',hi.trans hu,hj.trans hv',?_,?_⟩
    · rw [hreward,pay_three h hp.1 hl hr hw,hq]
      linarith [pay_nonneg hs'.1]
    intro c hc hmem
    rcases layer_dichotomy t hc with hc' | hc'
    · exact ((hex c hmem hc).1 hc').trans
        ((h.1 _ _ hp.1 p.first (before t) hp.1.1 hl
          ⟨le_rfl,hw.1,ht.le.trans hw.2.2⟩).2 c ⟨hp.2.1.trans_le hmem.1,hc'⟩)
    · exact ((hex c hmem hc).2 hc').trans
        ((h.1 _ _ hp.1 (after t) p.last hr hp.1.2.1
          ⟨hw.1.trans ht.le,hw.2.2,le_rfl⟩).2 c ⟨hc',hmem.2.trans_eq hp.2.2.symm⟩)
  · have hu := splice_unaffected hnew hp (fun ha hb he => hh ⟨ha,hb,he⟩)
    exact ⟨p,hu,rfl,rfl,le_rfl,fun _ _ _ => rfl⟩

end TetrominoDeposition.Sh.Upright.Counting
