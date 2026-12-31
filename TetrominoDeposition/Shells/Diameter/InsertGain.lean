/-
Le Chen. Joining through a gain test and monotonicity of a lead. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Exterior
public import TetrominoDeposition.Shells.Diameter.Splice
public import TetrominoDeposition.Shells.Diameter.Panels
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {X Y : AxisZ} {S : Scales} {U : Region} {I : Set ℤ} {f : Price}
  {a T b z t u s d v A H D : ℝ} {floor : Option ℝ} {p q : History}

lemma panel_duration_gain (h : panel u t X p) : p.duration = t := by
  rw [History.duration,h.2.1,h.2.2]
  exact add_sub_cancel_left u t

lemma Bridge.leads (cut : Cutting X)
    (h : Bridge a T f U floor b u t (siteWindow z (A*S.W t)) (v*t+H*S.B t) X)
    (he : Gain S v u t z A H D X) :
    Leads a T f U floor b X := by
  obtain ⟨p,q,hp,hq,hi,hj,r,hf,hc⟩ := h
  obtain ⟨k,hk,hl,hr,_,hk'⟩ := he _ hi _ hj
  obtain ⟨w,hw,hs,he',hw'⟩ := splice_join cut hp hk hq hl.symm hr
  refine ⟨w,r+w.reward,⟨hw,r,by rwa [hs,he'],rfl⟩,hc.mono ?_⟩
  rw [History.cost,panel_duration_gain hk] at hk'
  rw [hw',Int.cast_add,Int.cast_add]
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

end TetrominoDeposition.Shells.Diameter
