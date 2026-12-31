/-
Le Chen. The quiet right face changes no endpoint reward. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Shells.Diameter.SpliceStay
public import TetrominoDeposition.Shells.Diameter.SpliceCut

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Diameter (slab panel splice_start splice_reward_cut splice_quiet splice_before_lt_after)

variable {X : AxisZ} {p : History} {a t : ℝ}

lemma cheap_start (h : Cutting X) (hp : slab a t X p) :
    p.start = p.site (before a) :=
  (splice_start h hp.1).trans (congrArg p.site hp.2.1)

lemma cheap_panel (h : Cutting X) (ht : 0 < t) (hq : ∀ z, ¬ Launch X (a+t) z)
    (hp : slab a t X p) (v : ℝ) :
    ∃ q : History, panel a t X q ∧ q.start = p.start ∧ q.cost v = p.cost v := by
  let c := before (a+t)
  have hlo : p.first ≤ c := hp.2.1.le.trans
    (Prod.Lex.toLex_lt_toLex.mpr (.inl (show a < a+t by exact lt_add_of_pos_right _ ht))).le
  have hhi : c ≤ p.last := (splice_before_lt_after _).le.trans hp.2.2.symm.le
  have hc : IsLayer none c := .inl rfl
  have hl := (h.1 p none hp.1 p.first c hp.1.1 hc ⟨le_rfl,hlo,hhi⟩).1
  have hr := (h.1 p none hp.1 c p.last hc hp.1.2.1 ⟨hlo,hhi,le_rfl⟩).1
  have hz := (splice_quiet hq (p := p.restrict c p.last) ⟨hr.1,rfl,hp.2.2⟩).2
  have he := splice_reward_cut h hp.1 (show p.On none c from ⟨hc,hlo,hhi⟩)
  rw [hz,add_zero] at he
  refine ⟨_,⟨hl.1,hp.2.1,rfl⟩,(splice_start h hp.1).symm,?_⟩
  have hs : time c = time p.last := by rw [hp.2.2]; rfl
  change v * (time c - time p.first) - _ = _
  rw [History.cost,History.duration,he,hs]

end TetrominoDeposition.Shells.Interior
