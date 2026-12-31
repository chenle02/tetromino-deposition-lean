/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. The price reader and optimal ordinary
paths have exactly the same winning sites. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofSlab
public import TetrominoDeposition.Shells.Selected.StayPositions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

open Shells
open Anchor (pre)
open Exchange (Whole toSlab toSlab_site moveLayer)
open Witness (ticket)

variable {Y : Cell.AxisZ} {H r : Time} {p q : History} {l : Ordered.Offers}
  {y x : ℤ} {W β s t : ℝ}

open Witness (arr cont high)
open Bar (edgeMarks)

lemma winning_site (U : UprightPaths.{u}) (hm : good m) (hr : r ≤ H)
    (hp : contender m (pre H) (pre 0) (ticket l) 0 p) :
    p.site (pre r) ∈ Bar.winSitesA m edgeMarks H (uprightOffers l) r := by
  obtain ⟨hp,v,M,hs,hM,hd⟩ := hp
  obtain ⟨k,hk,rfl⟩ := Witness.ticket_iff.mp hs
  have he := hM.unique (Witness.high_best U hm H l)
  obtain ⟨hf,hl,hps,hpe,-,hpa⟩ := Gradient.split_at U hm hp (c := pre r) (.inl rfl)
    ⟨(Gradient.pre_span hr).2.2.1,(Gradient.pre_span bot_le).2.2.1⟩
  have ha := Witness.arr_ge (l := l) U hm hr hf (Witness.ticket_iff.mpr
    ⟨k,hk.trans hps.symm,rfl⟩)
  rw [hpe] at ha
  obtain ⟨q,-,-,hb,hc⟩ := Witness.rest U hm r (p.site (pre r))
  have ht := hc _ hl rfl
  rw [hb] at ht
  apply (Witness.win hm hr).mpr
  refine le_antisymm (Witness.val_le hm hr l _) ?_
  rw [← Witness.high_coe hm]
  refine le_trans ?_ (add_le_add ha (WithBot.coe_le_coe.mpr ht))
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith

lemma path_at_winner (U : UprightPaths.{u}) (hm : good m) (hr : r ≤ H)
    (hx : x ∈ Bar.winSitesA m edgeMarks H (uprightOffers l) r) :
    ∃ p, contender m (pre H) (pre 0) (ticket l) 0 p ∧ p.site (pre r) = x := by
  have he := (Witness.win hm hr).mp hx
  rw [← Witness.high_coe hm] at he
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (show arr m r H l x ≠ ⊥ from fun e =>
    WithBot.coe_ne_bot (he.symm.trans (by rw [e,WithBot.bot_add])))
  rw [← hv,← WithBot.coe_add] at he
  obtain ⟨p,hp,hf,hs⟩ := Witness.arr_attained U hm hr hv.symm
  obtain ⟨q,hq,hsq,hv',-⟩ := Witness.rest U hm r x
  obtain ⟨hj,hst,-,hpay⟩ := Gradient.join U hm hp hq (hf.trans hsq.symm)
  obtain ⟨k,hk,rfl⟩ := Witness.ticket_iff.mp hs
  refine ⟨p.join q,⟨hj,_,_, Witness.ticket_iff.mpr ⟨k,hk.trans hst.symm,rfl⟩,
    Witness.high_best U hm H l,?_⟩,?_⟩
  · rw [hpay,hv',← WithBot.coe_inj.mp he,add_assoc,sub_self]
  · have hpj := (Selected.joined_sites (CuttingPlanarity.cutting _) hp hq
      (hf.trans hsq.symm)).1 (pre r) ⟨(Gradient.pre_span hr).2.2.1,le_rfl⟩
    rw [hpj,← hp.2.2]
    exact hf

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
