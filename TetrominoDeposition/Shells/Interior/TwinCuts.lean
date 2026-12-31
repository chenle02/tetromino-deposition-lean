/-
Le Chen. Removing quiet end faces and splitting a path into panels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Shells.Diameter.SplicePanels
public import TetrominoDeposition.Shells.Diameter.SpliceStay
public import TetrominoDeposition.Shells.Selected.PanelCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

variable {a t v : ℝ} {X : AxisZ} {p : History} {m : ℕ}

lemma twin_trim (h : Cutting X) (ht : 0 < t) (hq : ∀ z, ¬ Launch X (a+t) z)
    (hp : slab a t X p) :
    let q := p.restrict (before a) (before (a+t))
    panel a t X q ∧ q.start = p.start ∧ q.finish = p.finish ∧ q.reward = p.reward ∧
      q.cost v = p.cost v := by
  have hl : before a ≤ before (a+t) :=
    Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ ht))
  have hr := (Diameter.splice_before_lt_after (a+t)).le
  have hw : p.On none (before (a+t)) :=
    ⟨.inl rfl,hp.2.1.trans_le hl,hr.trans_eq hp.2.2.symm⟩
  obtain ⟨h₁,hs,hf⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.le,hl,hw.2.2⟩
  obtain ⟨h₂,hs',hf'⟩ := Diameter.splice_restrict h hp.1 (.inl rfl) (.inr (.inl rfl))
    ⟨hw.2.1,hr,hp.2.2.ge⟩
  obtain ⟨he,hz⟩ := Diameter.splice_quiet hq h₂
  have hu := Diameter.splice_reward_cut h hp.1 hw
  rw [hp.2.1,hp.2.2,hz,add_zero] at hu
  have hh := Diameter.splice_start h hp.1
  rw [hp.2.1] at hh
  refine ⟨h₁,hs.trans hh.symm,?_,hu.symm,?_⟩
  · rw [hf,History.finish,hp.2.2]
    exact hs'.symm.trans (he.symm.trans hf')
  · rw [History.cost,History.cost,← hu,History.duration,History.duration,hp.2.1,hp.2.2]
    rfl

lemma twin_panel_sum (h : Cutting X) (ht : 0 < t)
    (hp : panel a (m*t) X p) (v : ℝ) :
    (∀ j < m, panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, (splicePanel p a t j).cost v) = p.cost v := by
  have hw : p.Within (before a) (before (a+m*t)) := by
    rw [← hp.2.1,← hp.2.2]
    exact ⟨le_rfl,hp.1.2.2.1,le_rfl⟩
  obtain ⟨ha,hb,_⟩ := Diameter.splice_panels h hp.1 ht.le hw v
  exact ⟨ha,hb,Selected.panel_cost_sum h hp.1 (Diameter.spliceFace_mono a ht.le)
    (fun _ => .inl rfl) (hp.2.1.trans (Diameter.spliceFace_zero a t).symm) hp.2.2 v⟩

lemma twin_panel_zero (h : Cutting X) (hp : panel a (m*t) X p) :
    (splicePanel p a t 0).start = p.start := by
  have hs := Diameter.splice_start h hp.1
  change p.site (spliceFace a t 0) = p.start
  rw [Diameter.spliceFace_zero,← hp.2.1,← hs]

end TetrominoDeposition.Shells.Interior
