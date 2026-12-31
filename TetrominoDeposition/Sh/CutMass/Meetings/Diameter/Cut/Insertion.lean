/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: Exterior, Splice, InsertGain. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Scores
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab Avoids splice_persist splice_unaffected splice_two panel_duration_gain)

universe u

section

variable {X Y : AxisZ} {S : Scales} {U : Region} {I : Set ℤ} {f : Price}
  {a T b z t u s d v A H D : ℝ} {floor : Option ℝ} {p q : History}

lemma Clears.mono (h : Clears a T f U floor X s) (hs : s ≤ d) :
    Clears a T f U floor X d :=
  ⟨fun _ hy => (h.1 _ hy).trans hs,fun p r hp hu => (h.2 p r hp hu).trans hs⟩

lemma Clears.persist {j : ℝ} {w : Cell.Tag}
    (h : Clears a T f U floor X s)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Clears a T f U floor Y s := by
  refine ⟨h.1,?_⟩
  rintro p x ⟨hp,hx⟩ hu
  refine h.2 p x ⟨splice_persist hp ?_,hx⟩ hu
  intro r _ _ e
  rw [hnew]
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  rintro ⟨rfl,rfl⟩
  apply hu (before r) (Or.inl rfl) _ hw
  constructor
  · rcases hj.1.eq_or_lt with he|he
    · rw [he]
    · exact (show before U.lo < before r from Prod.Lex.lt_iff.mpr (.inl he)).le
  · rcases hj.2.eq_or_lt with he|he
    · rw [he]
      exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,show (0:Fin 3) ≤ 2 by decide⟩)
    · exact (show before r < after U.hi from Prod.Lex.lt_iff.mpr (.inl he)).le

lemma Bridge.persist {j : ℝ} {w : Cell.Tag}
    (h : Bridge a T f U floor b u t I s X)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hr : j ∈ Ioo u (u+t))
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Bridge a T f U floor b u t I s Y := by
  obtain ⟨p,q,hp,hq,hi,hj',r,hf,hc⟩ := h
  refine ⟨p,q,splice_unaffected hnew hp ?_,splice_unaffected hnew hq ?_,
    hi,hj',r,hf,hc.persist hj hw hnew⟩
  · exact fun _ h => ((show before u < after j from Prod.Lex.lt_iff.mpr (.inl hr.1)).not_ge h).elim
  · exact fun h => ((show before j < before (u+t) from
      Prod.Lex.lt_iff.mpr (.inl hr.2)).not_ge h).elim

end

lemma splice_offer {X Y : AxisZ} {a T t s : ℝ} {z : Cell.Tag} {f : Price} {p : History}
    (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ r u, Launch Y r u ↔ Launch X r u ∨ (r = t ∧ u = z))
    (hp : Scores (slab a T X) f p s) :
    ∃ q r, Scores (slab a T Y) f q r ∧ s ≤ r := by
  obtain ⟨hp,r,hr,rfl⟩ := hp
  obtain ⟨q,hq,hi,hj,_,hm⟩ := Selected.stay_insert h h' hquiet hnew hp
  have hs := Sh.Crossing.Confined.length_le hp hq (fun s u hh => (hnew s u).mpr (.inl hh)) hm
  exact ⟨q,_,⟨hq,r,by rwa [hi,hj],rfl⟩,add_le_add le_rfl (Nat.cast_le.mpr hs)⟩

section

variable {X Y : AxisZ} {S : Scales} {U : Region} {I : Set ℤ} {f : Price}
  {a T b z t u s d v A H D : ℝ} {floor : Option ℝ} {p q : History}

lemma Bridge.leads (cut : Cutting X)
    (h : Bridge a T f U floor b u t (siteWindow z (A*S.W t)) (v*t+H*S.B t) X)
    (he : Gain S v u t z A H D X) :
    Leads a T f U floor b X := by
  obtain ⟨p,q,hp,hq,hi,hj,r,hf,hc⟩ := h
  obtain ⟨k,⟨hk,hl,hr⟩,_,hk'⟩ := he _ hi _ hj
  obtain ⟨h₁,h₂⟩ := splice_two cut hp hk hl.symm
  obtain ⟨h₃,h₄⟩ := splice_two cut h₁ hq (h₂.trans hr)
  refine ⟨_,_,⟨h₃,r,by rw [h₄]; exact hf,rfl⟩,hc.mono ?_⟩
  rw [Refill.cost,panel_duration_gain hk] at hk'
  rw [Anchor.pay_join,Anchor.pay_join]
  linarith only [hk']

lemma Leads.persist {j : ℝ} {w : Cell.Tag}
    (h : Leads a T f U floor b X)
    (cut : Cutting X) (cut' : Cutting Y)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hquiet : ∀ e, ¬ Launch X j e)
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Leads a T f U floor b Y := by
  obtain ⟨p,s,hp,hc⟩ := h
  obtain ⟨q,r,hq,hr⟩ := splice_offer cut cut' hquiet hnew hp
  exact ⟨q,r,hq,(hc.persist hj hw hnew).mono (sub_le_sub hr le_rfl)⟩

end

end TetrominoDeposition.Sh.Ramp.Cut
