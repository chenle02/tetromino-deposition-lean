/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. The rightmost slab paths give a common
site. The bar parent rule retains it at an earlier rational probe. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofWinSites
public import TetrominoDeposition.Sh.UprightMassProofPrefix
public import TetrominoDeposition.Bar.WinnerProofPaths
public import TetrominoDeposition.Bar.ParentProof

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

lemma chosen_pos (U : UprightPaths.{u}) (hm : good m) (h : Moves m H Y)
    (hh : 0 < (H:ℝ)) (hp : Trace.Chosen H l.site l.offer true Y p) :
    Bar.posA m Bar.edgeMarks H (uprightOffers l) (middle H) = p.site (Trace.centre H) := by
  obtain ⟨q,hq,rfl⟩ := from_slab h hp.1.1
  have hr := (mid_bounds hh).2
  have hwin := (near_iff (l := l) h hq).mp hp.1
  have hon : (toSlab H q).On none (Trace.centre H) := by
    obtain ⟨-,hf,hl⟩ := on_slab h hq
    refine ⟨.inl rfl,?_⟩
    rw [hf,hl,Trace.centre]
    exact ⟨Exchange.before_le (by positivity),by
      rw [before,after,Prod.Lex.toLex_le_toLex]
      exact .inl (by linarith)⟩
  apply IsGreatest.csSup_eq
  constructor
  · rw [← centre_eq, toSlab_site]
    exact winning_site U hm hr hwin
  intro x hx
  obtain ⟨a,ha,hx'⟩ := path_at_winner U hm hr hx
  have hh' := hp.2 _ ((near_iff (l := l) h (whole.mpr ha.1)).mpr ha) _ hon
  change (toSlab H a).site (Trace.centre H) ≤ _ at hh'
  rw [← centre_eq, toSlab_site, hx', centre_eq] at hh'
  exact hh'

lemma winners_meet (U : UprightPaths.{u}) (hm : good m) (h : Moves m d.H Y)
    (hh : 0 < (d.H:ℝ)) (hT : Trace.Together d.H W β Y)
    (hw : ∀ i, d.starts i → i ∈ siteWindow 0 W)
    (hleft : ∀ i, d.list.site i < d.list.j) :
    Bar.MeetBy m Bar.edgeMarks d.H d.H (uprightOffers d.list) := by
  obtain ⟨y,-,ht⟩ := hT
  have both (l : Ordered.Offers) (hl : ∀ i, d.starts (l.site i)) :
      Bar.posA m Bar.edgeMarks d.H (uprightOffers l) (middle d.H) = y := by
    obtain ⟨-, ⟨p,hp⟩, hy⟩ := ht l.size l.nonempty l.site (fun i => hw _ (hl i)) l.offer
    exact (chosen_pos (l := l) U hm h hh hp).trans (hy p hp)
  have h₁ := both d.list (fun i => .inr ⟨i,rfl⟩)
  have h₂ := both (Exchange.single d.list) (fun _ => .inl rfl)
  rw [Witness.single_pos] at h₂
  obtain ⟨hr,ht'⟩ := mid_bounds hh
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (show (0:ℝ) < middle d.H from hr)
  have hs : (z:ℝ).toNNReal ≤ middle d.H := Real.toNNReal_le_iff_le_coe.mpr hz'.le
  refine ⟨z,hz,hz'.le.trans (NNReal.coe_le_coe.mpr ht'),?_⟩
  exact (Bar.winnersOrdered Bar.barParentSelection _ hm d.H (uprightOffers d.list)
    hleft).2.2 _ _ hs ht' (h₁.trans h₂.symm)

lemma success (U : UprightPaths.{u}) (strict : Witness.Strict) (hm : good m)
    (h : Moves m d.H Y) (hh : 0 < (d.H:ℝ)) (hT : Trace.Together d.H W β Y)
    (hw : ∀ i, d.starts i → i ∈ siteWindow 0 W) (hleft : ∀ i, d.list.site i < d.list.j)
    (hs : 5*Real.log (2+d.n)^P₅+5 ≤ β) (hg : d.Simultaneous m C₅ P₅ D₀) :
    d.LateSuccess m := by
  refine ⟨winners_meet U hm h hh hT hw hleft,fun o h1 hq =>
    le_antisymm (le_of_not_gt ?_) (weight_nonneg d m o)⟩
  exact no_late U strict h hT hw hs h1 hq (hg.2 o hq).2

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
