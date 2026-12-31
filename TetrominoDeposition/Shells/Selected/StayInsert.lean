/-
Le Chen. Retaining the sites at every prescribed test under insertion. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.StayPositions
public import TetrominoDeposition.Shells.Selected.InspectPass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter

variable {X Y : AxisZ} {p : History} {a b : Layer} {t : ℝ} {z : Cell.Tag}

lemma stay_insert (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    (hp : p.Across X none a b) :
    ∃ q : History, q.Across Y none a b ∧ q.start = p.start ∧ q.finish = p.finish ∧
      p.reward ≤ q.reward ∧ ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c := by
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
    obtain ⟨hs',hf',hk⟩ := splice_stay hon
    have hfinish := hf.symm.trans (he'.trans (hs.trans he))
    obtain ⟨q,hq',hi,hj,hreward,hex⟩ := joined_exterior h' hy hs' hy'
      (hv.trans he) (hf'.trans (hfinish.symm.trans hu'.symm))
    refine ⟨q,hq',hi.trans hu,hj.trans hv',?_,?_⟩
    · rw [hreward,hk,splice_reward h hp.1 hl hr hw,hq]
      omega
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
    (hf : L.fits u r) (hp : L.passes v u r X p) :
    ∃ q, L.passes v u r Y q := by
  obtain ⟨q,hq,_,_,hr,hs⟩ := stay_insert h h' hquiet hnew hp.1
  refine ⟨q,hq,le_trans ?_ hp.2.1,fun i => ?_⟩
  · rw [History.cost,History.cost,History.duration,History.duration,hq.2.2,hq.2.1,
      hp.1.2.2,hp.1.2.1]
    exact sub_le_sub_left (Int.cast_le.mpr hr) _
  · rw [hs _ (hf i).1 (hf i).2.1]
    exact hp.2.2 i

end TetrominoDeposition.Shells.Selected
