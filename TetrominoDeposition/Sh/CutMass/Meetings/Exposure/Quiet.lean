/- Le Chen. V.1. Switching the last face at a deterministic quiet cut. Book, Chapters 16 and
20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Readers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

variable {X : AxisZ} {p q : History} {a b c : Layer} {t : ℝ}

def ending (p : History) (c : Layer) : History := {p with last := c}

lemma change_end (hp : p.Across X none a b) (hc : IsLayer none c) (ha : a ≤ c)
    (h : ∀ t z, Launch X t z → (after t ≤ b ↔ after t ≤ c)) :
    (ending p c).Across X none a c := by
  obtain ⟨⟨h₁,_,_,ho,hs,hm⟩,rfl,rfl⟩ := hp
  refine ⟨⟨h₁,hc,ha,ho,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨hk,hu,w,hl,hr⟩ := hs d hd
    refine ⟨hk,?_,w,hl,hr⟩
    obtain ⟨u,e,he,_,hu',_⟩ := splice_required.mp hr
    exact hu'.trans_le ((h u _ he).mp (hu'.symm.trans_le hu))
  · intro x y z hx hy hr
    obtain ⟨u,e,he,_,hy',_⟩ := splice_required.mp hr
    exact hm x y z hx (hy'.trans_le ((h u _ he).mpr (hy'.symm.trans_le hy))) hr

lemma quiet_le (h : ∀ z, ¬ Launch X t z) (u : ℝ) (z : Tag) (hu : Launch X u z) :
    after u ≤ before t ↔ after u ≤ after t := by
  refine ⟨fun e => e.trans (splice_before_lt_after _).le,fun e => ?_⟩
  have he : u ≤ t := Prod.Lex.monotone_fst _ _ e
  exact Prod.Lex.toLex_le_toLex.mpr (.inl (he.lt_of_ne fun h' => h z (h' ▸ hu)))

lemma quiet_site (h : ∀ z, ¬ Launch X t z) (hp : p.Valid X none) :
    p.site (before t) = p.site (after t) := by
  refine trace_idle (c := after t) ⟨(splice_before_lt_after t).le,le_rfl⟩ ?_
  intro d hd hmem
  obtain ⟨_,e,he⟩ := action_before hp d hd
  have heq : time d.post = t :=
    le_antisymm (Prod.Lex.monotone_fst _ _ hmem.2) (Prod.Lex.monotone_fst _ _ hmem.1)
  rw [heq] at he
  exact h _ he

lemma pad (h : ∀ z, ¬ Launch X t z) (hp : p.Across X none a (before t)) :
    (ending p (after t)).Across X none a (after t) :=
  change_end hp (.inr (.inl rfl)) ((hp.2.1.symm.trans_le
    (hp.1.2.2.1.trans_eq hp.2.2)).trans (splice_before_lt_after t).le) (quiet_le h)

lemma pad_apart (h : ∀ z, ¬ Launch X t z) (hp : p.Across X none a (before t))
    (hq : q.Valid X none) (hn : q.first ≤ a) (hd : p.Apart q none) :
    (ending p (after t)).Apart q none := by
  rintro c ⟨hc,hc',he⟩
  change p.site c = q.site c at he
  rcases layer_dichotomy t hc.1 with hl|hl
  · exact hd c ⟨⟨hc.1,hc.2.1,hl.trans_eq hp.2.2.symm⟩,hc',he⟩
  · have heq : c = after t := le_antisymm hc.2.2 hl
    subst c
    have hf : p.first ≤ before t := hp.1.2.2.1.trans_eq hp.2.2
    refine hd (before t) ⟨⟨.inl rfl,hf,hp.2.2.ge⟩,
      ⟨.inl rfl,(hn.trans_eq hp.2.1.symm).trans hf,
        (splice_before_lt_after t).le.trans hc'.2.2⟩,?_⟩
    exact (quiet_site h hp.1).trans (he.trans (quiet_site h hq).symm)

lemma ending_cost (hp : p.last = b) (hc : time c = time b) (v : ℝ) :
    cost v (ending p c) = cost v p := by
  change v * (time c - time p.first) - pay p = v * (time p.last - time p.first) - pay p
  rw [hp,hc]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
