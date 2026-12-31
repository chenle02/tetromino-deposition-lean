/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Apply IV.3 to the past slab. Changing the terminal
face at zero preserves tickets, decisions and sites. See R4 UprightRefillProofSlab for the
positive-slab convention. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofClose
public import TetrominoDeposition.Exchange.CutsEarly

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {H : Time} {A : Ordered.Offers} {U : Cell.RecordZ} {m : Counts}
  {p q : History} {B D : ℝ}

open Exchange (pastAxis Whole endAt)
open Exchange.Early (axis slab_mem slab_of)

lemma whole_iff : path m (pre H) (pre 0) p ↔ Whole m full H p := by
  have h : Anchor.axis m = pastAxis m full := by
    refine Prod.ext ?_ rfl
    funext z u
    simp [Anchor.axis,pastAxis,Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,
      Cell.splitCount,Cell.hits]
  simp only [Anchor.path,h,pre,NNReal.coe_zero,neg_zero,Whole]

lemma past_scores : Priced.Scores (axis U m full) (-(H : ℝ)) H (Free A.site A.offer) =
    totals m (pre H) (pre 0) (Free A.site A.offer) := by
  ext a
  constructor
  · rintro ⟨q,hq,hs⟩
    obtain ⟨p,hp,rfl⟩ := slab_of hq
    rw [paid] at hs
    exact ⟨p,whole_iff.mpr hp,paid.mpr hs⟩
  · rintro ⟨p,hp,hs⟩
    rw [paid] at hs
    exact ⟨_,slab_mem (whole_iff.mp hp),paid.mpr hs⟩

lemma past_near (hp : contender m (pre H) (pre 0) (Free A.site A.offer) B p) :
    Priced.Near (axis U m full) (-(H : ℝ)) H (Free A.site A.offer) B
      (endAt (Shells.after 0) p) := by
  obtain ⟨hv,a,M,hf,hm,hle⟩ := hp
  rw [paid] at hf
  exact ⟨slab_mem (whole_iff.mp hv),a,M,paid.mpr hf,by rw [past_scores]; exact hm,hle⟩

lemma past_cut (hp : contender m (pre H) (pre 0) (Free A.site A.offer) B p)
    {t : Time} (ht : t ≤ H) : (endAt (Shells.after 0) p).On none (pre t) := by
  refine ⟨Exchange.Windows.layer_before _ _,?_,?_⟩
  · change p.first ≤ pre t
    rw [hp.1.2.1]
    exact Exchange.Windows.before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr ht))
  · exact (Exchange.Windows.before_iff.mpr (neg_nonpos.mpr t.2)).trans
      Exchange.Windows.zero_after.le

lemma past_close (h : ¬ Priced.Wide (-(H : ℝ)) H B D (.free A.site) A.offer
    (axis U m full)) (hp : contender m (pre H) (pre 0) (Free A.site A.offer) B p)
    (hq : contender m (pre H) (pre 0) (Free A.site A.offer) B q) {t : Time} (ht : t ≤ H) :
    |(p.site (pre t) : ℝ) - q.site (pre t)| ≤ D := by
  exact le_of_not_gt fun hw =>
    h ⟨pre t,_,_,past_near hp,past_near hq,past_cut hp ht,past_cut hq ht,hw⟩

end TetrominoDeposition.Sh.Upright.Refill.First
