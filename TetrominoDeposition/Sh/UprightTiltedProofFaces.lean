/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Retain both terminal
faces and any initial decision. Adapted from Shells.Diameter.SpliceStay,
Shells.Interior.TwinCuts and Shells.Tilted.UniformTilt.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofCut
public import TetrominoDeposition.Shells.Tilted.UniformTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter

lemma cost_join {p q : History} (v : ℝ) (h : p.last = q.first) :
    cost v (p.join q) = cost v p + cost v q := by
  rw [cost,cost,cost,join_pay]
  simp only [History.duration,History.join,h]
  ring

variable {X : AxisZ} {p : History} {a t v : ℝ}

lemma empty_quiet (hquiet : ∀ u, ¬ Launch X t u)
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

lemma trim (h : Cutting X) (ht : 0 < t) (hq : ∀ z, ¬ Launch X (a+t) z)
    (hp : slab a t X p) :
    let q := p.restrict (before a) (before (a+t))
    Diameter.panel a t X q ∧ q.start = p.start ∧ q.finish = p.finish ∧ Upright.pay q = Upright.pay p ∧
      Upright.cost v q = Upright.cost v p := by
  have hl : before a ≤ before (a+t) :=
    Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ ht))
  have hr := (Diameter.splice_before_lt_after (a+t)).le
  have hw : p.On none (before (a+t)) :=
    ⟨.inl rfl,hp.2.1.trans_le hl,hr.trans_eq hp.2.2.symm⟩
  obtain ⟨h₁,hs,hf⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.le,hl,hw.2.2⟩
  obtain ⟨h₂,hs',hf'⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inr (.inl rfl))
    ⟨hw.2.1,hr,hp.2.2.ge⟩
  obtain ⟨he,hz⟩ := empty_quiet hq h₂
  have hu := cut_pay h hp.1 hw
  rw [hp.2.1,hp.2.2,hz,add_zero] at hu
  have hh := Diameter.splice_start h hp.1
  rw [hp.2.1] at hh
  refine ⟨h₁,hs.trans hh.symm,?_,hu.symm,?_⟩
  · rw [hf,History.finish,hp.2.2]
    exact hs'.symm.trans (he.symm.trans hf')
  · rw [Upright.cost,Upright.cost,← hu,History.duration,History.duration,hp.2.1,hp.2.2]
    rfl

/-- A path between any two layers at the end times is no better than a Diameter.panel path. -/
lemma any_layers {X : AxisZ} (hr : RegularAxis X) (hc : Cutting X) {e t : ℝ} (ht : 0 < t)
    (hquiet : ∀ z, ¬ Launch X (e+t) z) {a b : Layer} (ha : IsLayer none a) (hb : IsLayer none b)
    (hae : time a = e) (hbe : time b = e+t) {q : History} (hq : q.Across X none a b) (w : ℝ) :
    ∃ p, Diameter.panel e t X p ∧ p.start = q.start ∧ p.finish = q.finish ∧ Upright.cost w p ≤ Upright.cost w q := by
  have hea : before e ≤ a := by
    rcases ha with h | h | h
    · rw [h,hae]
    · rw [h,hae]
      exact (splice_before_lt_after e).le
    · exact (h.1 rfl).elim
  obtain ⟨s,hs,hx,hy,hsc⟩ := Slab.staying hr (.inl rfl) ha hea q.start w
  have hj := Variables.join_endpoints hc ⟨hs,hx,hy⟩ ⟨hq,rfl,rfl⟩
  have hcost : Upright.cost w (s.join q) ≤ Upright.cost w q := by
    rw [cost_join w (hs.2.2.trans hq.2.1.symm)]
    have : time (before e) = e := rfl
    rw [hae,this,sub_self,mul_zero] at hsc
    linarith
  rcases hb with h | h | h
  · rw [h,hbe] at hj
    exact ⟨_,hj.1,hj.2.1,hj.2.2,hcost⟩
  · rw [h,hbe] at hj
    obtain ⟨h₁,h₂,h₃,-,h₄⟩ := trim (v := w) hc ht hquiet hj.1
    exact ⟨_,h₁,h₂.trans hj.2.1,h₃.trans hj.2.2,h₄.trans_le hcost⟩
  · exact (h.1 rfl).elim

end TetrominoDeposition.Sh.Upright.TiltedPanel
