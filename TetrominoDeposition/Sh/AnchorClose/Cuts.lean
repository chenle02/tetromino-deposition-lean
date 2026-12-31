/- Le Chen. V.3. Quiet end faces and the sum of square panel costs. Book, Chapters 16 and 20.
Adapted from Shells.Interior.TwinCuts and Shells.Diameter.SpliceStay. -/
module

public import TetrominoDeposition.Sh.AnchorClose.World
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Pay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

open Diameter (splicePanel)

lemma quiet_pay {t : ℝ} {X : AxisZ} {p : History} (hquiet : ∀ u, ¬ Launch X t u)
    (hp : p.Across X none (before t) (after t)) :
    Anchor.pay p = 0 := by
  have he : p.steps = [] := by
    cases he : p.steps with
    | nil => rfl
    | cons d ds =>
      obtain ⟨_,hb,c,hc,hr⟩ := hp.1.2.2.2.2.1 d (by rw [he]; exact List.mem_cons_self)
      obtain ⟨s,e,hs,rfl,he',_⟩ := Diameter.splice_required.mp hr
      have hst := Diameter.splice_instant_eq (hp.2.1.symm.trans_le hc)
        (he'.symm.trans_le (hb.trans_eq hp.2.2))
      exact (hquiet _ (hst ▸ hs)).elim
  simp [Anchor.pay,he]

variable {a t v : ℝ} {X : AxisZ} {p : History} {m : ℕ}

lemma trim (h : Cutting X) (ht : 0 < t) (hq : ∀ z, ¬ Launch X (a+t) z)
    (hp : slab a t X p) :
    let q := p.restrict (before a) (before (a+t))
    panel a t X q ∧ q.start = p.start ∧ q.finish = p.finish ∧ Anchor.pay q = Anchor.pay p ∧
      Refill.cost v q = Refill.cost v p := by
  have hl : before a ≤ before (a+t) :=
    Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ ht))
  have hr := (Diameter.splice_before_lt_after (a+t)).le
  have hw : p.On none (before (a+t)) :=
    ⟨.inl rfl,hp.2.1.trans_le hl,hr.trans_eq hp.2.2.symm⟩
  obtain ⟨h₁,hs,hf⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.le,hl,hw.2.2⟩
  obtain ⟨h₂,hs',hf'⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inr (.inl rfl))
    ⟨hw.2.1,hr,hp.2.2.ge⟩
  have he := (Diameter.splice_quiet hq h₂).1
  have hz := quiet_pay hq h₂
  have hu : Anchor.pay p = Anchor.pay (p.restrict p.first (before (a+t))) +
      Anchor.pay (p.restrict (before (a+t)) p.last) :=
    Crossing.Slab.III2.Panel.cut_pay h hp.1 hw
  rw [hp.2.1,hp.2.2,hz,add_zero] at hu
  have hh := Diameter.splice_start h hp.1
  rw [hp.2.1] at hh
  refine ⟨h₁,hs.trans hh.symm,?_,hu.symm,?_⟩
  · rw [hf,History.finish,hp.2.2]
    exact hs'.symm.trans (he.symm.trans hf')
  · rw [Refill.cost,Refill.cost,← hu,History.duration,History.duration,hp.2.1,hp.2.2]
    rfl

lemma panel_total (h : Cutting X) (ht : 0 < t)
    (hp : panel a (m*t) X p) (v : ℝ) :
    (∀ j < m, panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, Refill.cost v (splicePanel p a t j)) = Refill.cost v p := by
  have hw : p.Within (before a) (before (a+m*t)) := by
    rw [← hp.2.1,← hp.2.2]
    exact ⟨le_rfl,hp.1.2.2.1,le_rfl⟩
  obtain ⟨ha,hb,_⟩ := Diameter.splice_panels h hp.1 ht.le hw v
  exact ⟨ha,hb,Crossing.Slab.III2.Panel.pay_sum h hp.1 (Diameter.spliceFace_mono a ht.le)
    (fun _ => .inl rfl) (hp.2.1.trans (Diameter.spliceFace_zero a t).symm) hp.2.2 v⟩

end TetrominoDeposition.Sh.SquareClose
