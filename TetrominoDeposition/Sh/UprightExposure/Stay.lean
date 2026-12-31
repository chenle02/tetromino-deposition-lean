/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Shells.Selected.{StayPositions,StayInsert}
and Shells.Diameter.SpliceStay for upright payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Read
public import TetrominoDeposition.Sh.UprightMeet.PanelPay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Selected hiding Chosen Observed Avoiding Exposure Draw
open Cell (AxisZ)
open Diameter (slab)

open Diameter

variable {X Y : AxisZ} {p q w : History} {a b : Layer} {t : ℝ} {z : Cell.Tag}

lemma joined_exterior {t : ℝ} (h : Cutting X)
    (hp : p.Across X none a (before t)) (hw : w.Across X none (before t) (after t))
    (hq : q.Across X none (after t) b) (h₁ : p.finish = w.start) (h₂ : w.finish = q.start) :
    ∃ r : History, r.Across X none a b ∧ r.start = p.start ∧ r.finish = q.finish ∧
      pay r = pay p + pay w + pay q ∧
      ∀ c ∈ Icc a b, IsLayer none c →
        (c ≤ before t → r.site c = p.site c) ∧ (after t ≤ c → r.site c = q.site c) := by
  obtain ⟨hk,hf⟩ := splice_two h hp hw h₁
  obtain ⟨hr,hg⟩ := splice_two h hk hq (hf.trans h₂)
  obtain ⟨hl,hu⟩ := joined_sites h hk hq (hf.trans h₂)
  refine ⟨_,hr,rfl,hg,by rw [Meet.pay_join,Meet.pay_join],?_⟩
  intro c hc _
  exact ⟨fun ha => (hl c ⟨hc.1,ha.trans (splice_before_lt_after t).le⟩).trans
    ((joined_sites h hp hw h₁).1 c ⟨hc.1,ha⟩),fun hb => hu c ⟨hb,hc.2⟩⟩

lemma splice_quiet (hquiet : ∀ u, ¬ Launch X t u)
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

lemma stay_insert (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ u, ¬ Launch X t u)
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
    obtain ⟨he',hq⟩ := splice_quiet hquiet hm
    have hy := splice_unaffected hnew h₁ (fun _ hbad => (ht.not_ge hbad).elim)
    have hy' := splice_unaffected hnew h₂ (fun hbad _ => (ht.not_ge hbad).elim)
    have hon : ∀ u, Launch Y t u ↔ u = z := by
      intro u
      simp only [hnew,hquiet u,false_or,eq_self,true_and]
    obtain ⟨hs',hf',_⟩ := splice_stay hon
    have hfinish := hf.symm.trans (he'.trans (hs.trans he))
    obtain ⟨q,hq',hi,hj,hreward,hex⟩ := joined_exterior h' hy hs' hy'
      (hv.trans he) (hf'.trans (hfinish.symm.trans hu'.symm))
    refine ⟨q,hq',hi.trans hu,hj.trans hv',?_,?_⟩
    · have hk : pay (spliceStay t z) = 1 := by
        have h4 : Graphical.weight (1,z.2) 0 0 = 4 := by
          rcases z with ⟨i,e⟩
          cases e <;> dsimp only <;> decide
        norm_num [pay,Bar.historyReward,spliceStay,Bar.actionReward,h4]
      have heq := Meet.pay_split (splice_restrict h hp.1 hp.1.1 hr ⟨le_rfl,hw.1.trans ht.le,hw.2.2⟩).1.1 (before t)
      change pay (p.restrict p.first (after t)) =
        pay ((p.restrict p.first (after t)).restrict p.first (before t)) +
        pay ((p.restrict p.first (after t)).restrict (before t) (after t)) at heq
      rw [Meet.pay_nested p le_rfl ht.le,Meet.pay_nested p hw.1 le_rfl,hq] at heq
      rw [hreward,hk,Meet.pay_split hp.1 (after t),heq]
      linarith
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

lemma passing_insert {L : Test} {u r v : ℝ} (h : Cutting X) (h' : Cutting Y)
    (hquiet : ∀ w, ¬ Launch X t w)
    (hnew : ∀ s w, Launch Y s w ↔ Launch X s w ∨ (s = t ∧ w = z))
    (hf : L.fits u r) (hp : Passes v u r L X p) :
    ∃ q, Passes v u r L Y q := by
  obtain ⟨q,hq,_,_,hr,hs⟩ := stay_insert h h' hquiet hnew hp.1
  refine ⟨q,hq,le_trans ?_ hp.2.1,fun i => ?_⟩
  · rw [cost,cost,History.duration,History.duration,hq.2.2,hq.2.1,
      hp.1.2.2,hp.1.2.1]
    exact sub_le_sub_left hr _
  · rw [hs _ (hf i).1 (hf i).2.1]
    exact hp.2.2 i

end TetrominoDeposition.Sh.Upright.Trace
