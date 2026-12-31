/-
Le Chen. A part of the proof: `Exchange/MatchCoupled` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchCoupled
public import TetrominoDeposition.Mix.CutMatchCoupledTarget
public import TetrominoDeposition.Exchange.MatchCoupledTarget
public import TetrominoDeposition.Exchange.MatchAxis
public import TetrominoDeposition.Shells.Lines.Shared

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Shells Shells.Lines Shells.Insertion Shells.Insertion.Split
open Shells.Variables (side)
open Shells.Fresh (regular_iff)
open Cell (AxisZ Tag RecordZ stored)
open Graphical (Counts)

/-- The box |t| < r about the cut gives the refill up to the horizon of the hole. -/
lemma swapped_refill {S : Spans} {r D : ℝ} (hr : 0 < r) {X Y : AxisZ}
    (hX : RegularAxis X) (hY : RegularAxis Y) :
    swapped (box (-r) r (D*S.W r)) (-r,0) (X,Y) = Cell.refill (hole S r D 1) X Y := by
  have hc (p : Tag) : cut (box (-r) r (D*S.W r)) (-r,0) r p.1 = hole S r D 1 p := by
    simp only [cut,hole,sub_zero,box_sites,one_mul]
  have hz (p : Tag) : cut (box (-r) r (D*S.W r)) (-r,0) (-r) p.1 = 0 := by
    simp only [cut,Real.toNNReal_of_nonpos (neg_nonpos.mpr hr.le),ite_self]
  have he : -r+(box (-r) r (D*S.W r)).span = r := by change -r+(r - -r) = r; ring
  have key {x y : RecordZ} (hx : ∀ p, x p 0 = 0) (hy : ∀ p, y p 0 = 0) (p : Tag)
      (t : Graphical.Time) (e : Bool) :
      (Selected.patchChain (Split.cuts (box (-r) r (D*S.W r)) (-r,0) e) (x,y)).1 p t =
        Cell.splice (hole S r D 1) x y p t := by
    have hl : Split.cuts (box (-r) r (D*S.W r)) (-r,0) e =
        [cut (box (-r) r (D*S.W r)) (-r,0) (-r),cut (box (-r) r (D*S.W r)) (-r,0) r] := by
      cases e <;> simp only [Split.cuts,he,neg_neg,ite_true,Bool.false_eq_true,ite_false]
    simp only [hl,Selected.patchChain,comp_apply,id_eq,Cell.halfSwap,Cell.splice,
      Selected.patchHorizon,hc,hz,min_zero,zero_min,hx,hy]
    ring
  have h₁ := regular_zero hX
  have h₂ := regular_zero hY
  refine Prod.ext (funext fun p => funext fun t => ?_) (funext fun p => funext fun t => ?_)
  · exact key (fun p => (h₁ p).1) (fun p => (h₂ p).1) p t true
  · exact key (fun p => (h₁ p).2) (fun p => (h₂ p).2) p t false

variable {read : Reader} {b c : Band} {o q : Origin}

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} {θ : Measure Exchange.Clock}
  [IsProbabilityMeasure θ]

variable (h : MarkedClocks α P N B) (he : Extraction read)
  (hθ : θ.map Subtype.val = (P.prod P).map (Prod.map (stored N B) (stored N B)))

include h he hθ

end Law

theorem coupledAssignments : CoupledAssignments := by
  intro α _ Ω _ P _ N B h μ S r D hr hD θ _ hθ
  have hs := Cell.stored_meas h
  have hμ : μ = (P.prod P).map (Prod.map (stored N B) (stored N B)) :=
    Measure.map_prod_map _ _ hs hs
  rw [hμ] at hθ ⊢
  have he := reader_extract
  let b := box (-r) r (D*S.W r)
  have hb : 0 < b.span := by change 0 < r - -r; linarith
  refine ⟨fun lo hi x hlt _ => ?_,glued reader b (-r,0),glued_meas he hb,?_,?_⟩
  · rw [← box_strip]
    exact single_coupled h he hθ (sub_pos.mpr hlt)
  · refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    by_cases hk : k = l
    · subst hk
      refine .of_forall fun X => ?_
      simp only [glued,assigned,ite_true]
      cases k <;> rfl
    filter_upwards [(sides_law hk).quasiMeasurePreserving.ae (fits_ae h he b (-r,0) hθ)] with X hX
    rw [glued,ite_eq_right hk,(join_val he hb _ _).1 hX,swapped_refill hr (side k X).2 (side l X).2,
      assigned,ite_eq_right hk]
    cases k <;> cases l <;> first | exact absurd rfl hk | rfl
  · intro l lo hi x h₁ h₂ h₃ _ h₅
    rw [← box_strip]
    refine glued_coupled h he hθ hb (sub_pos.mpr h₂) (fun t i ht => ?_) l
    obtain ⟨⟨k₁,k₂⟩,k₃⟩ := ht
    change lo < t at k₁
    change t < lo+(hi-lo) at k₂
    change i-0 ∈ (box lo hi x).sites at k₃
    rw [sub_zero,box_sites] at k₃
    refine ⟨⟨h₁.trans_lt k₁,?_⟩,?_⟩
    · change t < -r+(r - -r); linarith
    · change i-0 ∈ (box (-r) r (D*S.W r)).sites
      rw [sub_zero,box_sites]
      exact k₃.trans h₅

end TetrominoDeposition.Mix.CutMatching
