/-
Le Chen. A part of the proof: the assignments of a pair of clocks are coupled systems.
Book, Chapter 16. An assignment is a join of one copy into the other. On a strip in the hole
the interior copy is replaced by an independent clock, which keeps the law of the pair.
-/
module

public import TetrominoDeposition.Exchange.MatchCoupledTarget
public import TetrominoDeposition.Exchange.MatchAxis
public import TetrominoDeposition.Shells.Lines.Shared

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Lines Shells.Insertion Shells.Insertion.Split
open Shells.Variables (Scales side)
open Shells.Fresh (regular_iff)
open Cell (AxisZ Tag RecordZ stored)
open Graphical (Counts)

/-- The sites |i| ≤ x and the times from lo to hi. -/
def box (lo hi x : ℝ) : Band := ⟨hi-lo,Finset.Icc (-⌊x⌋) ⌊x⌋⟩

lemma box_sites {lo hi x : ℝ} (i : ℤ) : i ∈ (box lo hi x).sites ↔ |(i:ℝ)| ≤ x := by
  rw [box,Finset.mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]

lemma box_strip (lo hi x : ℝ) : strip (box lo hi x) (lo,0) = ⟨lo,hi,siteWindow 0 x⟩ := by
  have h : {i : ℤ | i-0 ∈ (box lo hi x).sites} = siteWindow 0 x := by
    ext i
    change i-0 ∈ (box lo hi x).sites ↔ |(i:ℝ)-0| ≤ x
    rw [sub_zero,sub_zero,box_sites]
  change Diameter.Region.mk lo (lo+(hi-lo)) {i : ℤ | i-0 ∈ (box lo hi x).sites} = _
  rw [h,add_sub_cancel]

lemma regular_zero {X : AxisZ} (hX : RegularAxis X) (p : Tag) : X.1 p 0 = 0 ∧ X.2 p 0 = 0 :=
  ⟨(half_channel (regular_iff.mp hX).1 p).1,(half_channel (regular_iff.mp hX).2 p).1⟩

/-- The box |t| < r about the cut gives the refill up to the horizon of the hole. -/
lemma swapped_refill {S : Scales} {r D : ℝ} (hr : 0 < r) {X Y : AxisZ}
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

/-- The assignment (k,l) as a clock. -/
def glued (read : Reader) (b : Band) (o : Origin) (X : Clock × Clock) (k l : Bool) : Clock :=
  if k = l then side k X else join read b o (side l X) (side k X)

/-- The copy l takes the launches of w in a strip. -/
def renewed (read : Reader) (c : Band) (q : Origin) (l : Bool) (w : Clock)
    (X : Clock × Clock) : Clock × Clock :=
  if l then (join read c q w X.1,X.2) else (X.1,join read c q w X.2)

lemma side_meas (k : Bool) : Measurable (fun X : Clock × Clock => side k X) := by
  cases k
  exacts [measurable_snd,measurable_fst]

lemma glued_meas (he : Extraction read) (hb : 0 < b.span) (k l : Bool) :
    Measurable fun X => glued read b o X k l := by
  unfold glued
  split_ifs
  · exact side_meas k
  · exact (join_meas he hb).comp ((side_meas l).prodMk (side_meas k))

lemma renewed_meas (he : Extraction read) (hc : 0 < c.span) (l : Bool) :
    Measurable (uncurry (renewed read c q l)) := by
  have h (e : Bool) := (join_meas (o := q) he hc).comp
    (measurable_fst.prodMk ((side_meas e).comp measurable_snd))
  cases l
  exacts [measurable_snd.fst.prodMk (h false),(h true).prodMk measurable_snd.snd]

lemma join_launch (he : Extraction read) (hb : 0 < b.span) {X Y : Clock}
    (h : Fits read b o X.1 Y.1) (t : ℝ) (z : Tag) :
    (Inside b o t z.1 → (Launch (join read b o X Y).1 t z ↔ Launch X.1 t z)) ∧
      (¬ Inside b o t z.1 → (Launch (join read b o X Y).1 t z ↔ Launch Y.1 t z)) := by
  rw [(join_val he hb X Y).1 h]
  exact (h.regular he hb X.2 Y.2).2 t z

/-- Joins into nested boxes. -/
lemma join_join (he : Extraction read) (hb : 0 < b.span) (hc : 0 < c.span)
    (hi : ∀ t i, Inside c q t i → Inside b o t i) {w X Y : Clock}
    (h₁ : Fits read c q w.1 X.1) (h₂ : Fits read b o (join read c q w X).1 Y.1)
    (h₃ : Fits read b o X.1 Y.1) (h₄ : Fits read c q w.1 (join read b o X Y).1) :
    join read b o (join read c q w X) Y = join read c q w (join read b o X Y) := by
  refine Subtype.ext (axis_ext (Subtype.property _) (Subtype.property _) fun t z => ?_)
  have k₁ := join_launch he hc h₁ t z
  have k₂ := join_launch he hb h₂ t z
  have k₃ := join_launch he hb h₃ t z
  have k₄ := join_launch he hc h₄ t z
  by_cases hs : Inside c q t z.1
  · rw [k₂.1 (hi _ _ hs),k₁.1 hs,k₄.1 hs]
  · rw [k₄.2 hs]
    by_cases hl : Inside b o t z.1
    · rw [k₂.1 hl,k₁.2 hs,k₃.1 hl]
    · rw [k₂.2 hl,k₃.2 hl]

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} {θ : Measure Clock}
  [IsProbabilityMeasure θ]

lemma sides_law {k l : Bool} (h : k ≠ l) :
    MeasurePreserving (fun X : Clock × Clock => (side l X,side k X)) (θ.prod θ) (θ.prod θ) := by
  cases k <;> cases l
  · exact absurd rfl h
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_swap
  · exact absurd rfl h

lemma side_law (k : Bool) : MeasurePreserving (fun X : Clock × Clock => side k X)
    (θ.prod θ) θ := by
  cases k
  exacts [measurePreserving_snd,measurePreserving_fst]

variable (h : MarkedClocks α P N B) (he : Extraction read)
  (hθ : θ.map Subtype.val = (P.prod P).map (Prod.map (stored N B) (stored N B)))

include h he hθ

omit [IsProbabilityMeasure θ] in
lemma join_pres (hb : 0 < b.span) (o : Origin) :
    MeasurePreserving (uncurry (join read b o)) (θ.prod θ) θ :=
  ⟨join_meas he hb,join_law h he hb o hθ⟩

lemma glued_law (hb : 0 < b.span) (k l : Bool) :
    MeasurePreserving (fun X => glued read b o X k l) (θ.prod θ) θ := by
  unfold glued
  split_ifs with hk
  · exact side_law k
  · exact (join_pres h he hθ hb o).comp (sides_law hk)

/-- The renewed pair has the law of the pair. -/
lemma renewed_law (hc : 0 < c.span) (l : Bool) :
    MeasurePreserving (uncurry (renewed read c q l)) (θ.prod (θ.prod θ)) (θ.prod θ) := by
  have hj := join_pres h he hθ hc q
  cases l
  · have h₁ : MeasurePreserving (fun w : Clock × Clock × Clock => (w.2.1,w.1,w.2.2))
        (θ.prod (θ.prod θ)) (θ.prod (θ.prod θ)) :=
      (measurePreserving_prodAssoc θ θ θ).comp
        ((Measure.measurePreserving_swap.prod (MeasurePreserving.id θ)).comp
          (measurePreserving_prodAssoc θ θ θ).symm)
    exact ((MeasurePreserving.id θ).prod hj).comp h₁
  · exact (hj.prod (MeasurePreserving.id θ)).comp (measurePreserving_prodAssoc θ θ θ).symm

/-- The renewed copy gives the assignments with w in the strip. -/
lemma glued_renewed (hb : 0 < b.span) (hc : 0 < c.span)
    (hi : ∀ t i, Inside c q t i → Inside b o t i) (k l : Bool) :
    ∀ᵐ w ∂θ.prod (θ.prod θ), glued read b o (renewed read c q l w.1 w.2) k l =
      join read c q w.1 (glued read b o w.2 k l) := by
  have hs (X : Clock × Clock) (w : Clock) :
      side l (renewed read c q l w X) = join read c q w (side l X) := by cases l <;> rfl
  by_cases hk : k = l
  · subst hk
    exact .of_forall fun w => by simp only [glued,ite_true,hs]
  have ho (X : Clock × Clock) (w : Clock) : side k (renewed read c q l w X) = side k X := by
    cases k <;> cases l <;> first | exact absurd rfl hk | rfl
  have f₁ := (((MeasurePreserving.id θ).prod (side_law l)).quasiMeasurePreserving).ae
    (fits_ae h he c q hθ)
  have f₂ := (((sides_law hk).comp (renewed_law (q := q) h he hθ hc l)).quasiMeasurePreserving).ae
    (fits_ae h he b o hθ)
  have hp : MeasurePreserving Prod.snd (θ.prod (θ.prod θ)) (θ.prod θ) := measurePreserving_snd
  have f₃ := (((sides_law hk).comp hp).quasiMeasurePreserving).ae
    (fits_ae h he b o hθ)
  have f₄ := (((MeasurePreserving.id θ).prod (glued_law h he hθ (o := o) hb k l)
    ).quasiMeasurePreserving).ae (fits_ae h he c q hθ)
  filter_upwards [f₁,f₂,f₃,f₄] with w h₁ h₂ h₃ h₄
  change Fits read b o (side l (renewed read c q l w.1 w.2)).1
    (side k (renewed read c q l w.1 w.2)).1 at h₂
  change Fits read c q w.1.1 (glued read b o w.2 k l).1 at h₄
  rw [hs,ho] at h₂
  simp only [glued,ite_eq_right hk,hs,ho] at h₄ ⊢
  exact join_join he hb hc hi h₁ h₂ h₃ h₄

/-- Both assignments with the interior l, on a strip in the box. -/
theorem glued_coupled (hb : 0 < b.span) (hc : 0 < c.span)
    (hi : ∀ t i, Inside c q t i → Inside b o t i) (l : Bool) :
    Coupled ((θ.prod θ).map fun X k => glued read b o X k l)
      ((P.prod P).map (Prod.map (stored N B) (stored N B))) (strip c q) := by
  have hm : Measurable fun (X : Clock × Clock) k => glued read b o X k l :=
    Measurable.of_eval fun k => glued_meas he hb k l
  have hs := shared (ν := θ.prod θ) h he hc q hθ hm fun k => (glued_law h he hθ hb k l).map_eq
  have hr := renewed_law h he hθ (q := q) hc l
  have hl : (θ.prod θ).map (fun X k => glued read b o X k l) = (θ.prod (θ.prod θ)).map
      fun w k => join read c q w.1 (glued read b o w.2 k l) := by
    conv_lhs => rw [← hr.map_eq]
    rw [Measure.map_map hm hr.measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.mpr fun k => glued_renewed h he hθ hb hc hi k l] with w hw
    exact funext hw
  rw [hl]
  exact hs

/-- A single clock on any strip. -/
theorem single_coupled (hc : 0 < c.span) :
    Coupled (θ.map fun X (_ : Unit) => X)
      ((P.prod P).map (Prod.map (stored N B) (stored N B))) (strip c q) := by
  have hm : Measurable fun (X : Clock) (_ : Unit) => X := Measurable.of_eval fun _ => measurable_id
  have hs := shared (ν := θ) h he hc q hθ hm fun _ => Measure.map_id
  have hl : (θ.map fun X (_ : Unit) => X) = (θ.prod θ).map
      fun w (_ : Unit) => join read c q w.1 w.2 := by
    conv_lhs => rw [← join_law h he hc q hθ]
    rw [Measure.map_map hm (join_meas he hc)]
    rfl
  rw [hl]
  exact hs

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

end TetrominoDeposition.Exchange.Match
