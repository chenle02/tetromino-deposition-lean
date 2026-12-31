/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Equal sites may have several tickets. Keep their
maximum on the first face only. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofSlab
public import TetrominoDeposition.Sh.UprightRefillProofPriceRead
public import TetrominoDeposition.Shells.Variables.Stay
public import TetrominoDeposition.Shells.LineInput.Product

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Slab

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Shells.Count (whole)
open Films (Sees)
open Exchange.Moments (time_move)
variable {X : AxisZ} {m : Counts} {H : Time} {d : Data} {p q : History} {J : Bool} {c : Layer}

lemma offers (d : Data) (J : Bool) :
    Count.price (rewards d.list) J = Faces (arrive (Box.listOf d J)) Exchange.free := by
  cases J <;> rfl

lemma ticket {A : Ordered.Offers} {s : ℝ}
    (h : scored (Faces (arrive A) Exchange.free) p s) :
    ∃ i, p.start = A.site i ∧ s = A.offer i + pay p := by
  obtain ⟨_,⟨a,b,ha,hb,rfl⟩,rfl⟩ := h
  obtain ⟨i,hi,hv⟩ := arrive_some ha
  have hz : (0:ℝ) = b := WithBot.coe_injective hb
  exact ⟨i,hi.symm,by rw [hv,← hz,add_zero]⟩

lemma upgrade {A : Ordered.Offers} {s : ℝ}
    (h : ∃ i, p.start = A.site i ∧ s = A.offer i + pay p) :
    ∃ u, scored (Faces (arrive A) Exchange.free) (toSlab H p) u ∧ s ≤ u := by
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨u,hu,he⟩ := arrive_ge (l := A) k
  refine ⟨u + pay (toSlab H p),⟨u,⟨u,0,?_,rfl,(add_zero _).symm⟩,rfl⟩,?_⟩
  · change arrive A p.start = _
    rwa [hk]
  · rw [to_pay]
    gcongr

lemma value_ub (h : Sees d.H 0 m X) (hm : good m) {s : ℝ}
    (hs : s ∈ Counting.Scores d.H X (rewards d.list) J) :
    s ≤ Box.maximum m d.H (Box.listOf d J) := by
  obtain ⟨q,hq,hsc⟩ := hs
  obtain ⟨p,hp,rfl⟩ := backward h hq
  rw [offers] at hsc
  obtain ⟨i,hi,hv⟩ := ticket hsc
  rw [to_pay] at hv
  exact (Box.totals_max hm _ _).2 ⟨p,hp,i,hi,hv⟩

lemma value_max (h : Sees d.H 0 m X) (hm : good m) (J : Bool) :
    IsGreatest (Counting.Scores d.H X (rewards d.list) J)
      (Box.maximum m d.H (Box.listOf d J)) := by
  refine ⟨?_,fun _ hs => value_ub h hm hs⟩
  obtain ⟨p,hp,hi⟩ := (Box.totals_max hm (Box.listOf d J) d.H).1
  obtain ⟨u,hu,he⟩ := upgrade (H := d.H) hi
  have hv : u ∈ Counting.Scores d.H X (rewards d.list) J :=
    ⟨_,forward h hp,by rw [offers]; exact hu⟩
  rwa [he.antisymm (value_ub h hm hv)]

lemma near (h : Sees d.H 0 m X) (hm : good m) {b : ℝ} (hp : d.near m J b p) :
    Counting.Near d.H X (rewards d.list) J b (toSlab d.H p) := by
  obtain ⟨hq,s,hs,-,hd⟩ := (Box.near_iff hm).mp hp
  obtain ⟨u,hu,he⟩ := upgrade (H := d.H) hs
  exact ⟨forward h hq,_,_,by rw [offers];exact hu,value_max h hm J,by linarith⟩

lemma attained (hx : RegularAxis X) (hf : FiniteSearch X) (d : Data) :
    Counting.Reached d.H X (rewards d.list) := by
  intro J
  let A := Box.listOf d J
  let i : Fin A.size := ⟨0,A.nonempty⟩
  obtain ⟨p,⟨hp,hi,-⟩,-⟩ := Variables.stay hx (a := before 0) (b := after d.H)
    (.inl rfl) (.inr (.inl rfl)) (Count.window_start d.H.2) (A.site i) 0
  obtain ⟨u,hu,-⟩ := arrive_ge (l := A) i
  have he : (ExteriorPrice.scores (before 0) (after d.H) (arrive A) Exchange.free X).Nonempty :=
    ⟨u+pay p,p,hp,u,⟨u,0,by rw [hi];exact hu,rfl,(add_zero _).symm⟩,rfl⟩
  have hfin := ExteriorPrice.scores_finite (a := before 0) (c := after d.H) (T := Exchange.free)
    hf (PriceRead.arrive_finite A)
  simp only [Counting.Scores,offers]
  exact ⟨_,he.isGreatest_csSup hfin⟩

end TetrominoDeposition.Sh.Upright.Refill.Slab
