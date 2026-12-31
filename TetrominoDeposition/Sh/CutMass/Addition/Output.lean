/-
Le Chen. A3, Chapter 20. Decode one draw. Only full interaction occurs under the dominated
law. Use the clipped input for the draw and retain the original counts everywhere.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.Clip
public import TetrominoDeposition.Sh.CutMass.Addition.Good
public import TetrominoDeposition.Shells.Insertion.DrawUpdate
public import TetrominoDeposition.Shells.Common.DrawMass

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

open Anchor (launch_pre)
open Shells.Insertion
open Common (single source)
open HistoryJoin (count count_meas count_store)

variable {T : Time} {z : Point} {r W b u : ℝ} {n m : Counts} {X Y : AxisZ}
  {read : Reader} {q : Request} {k : Request → Rule} {s : Seeds Unit}

def fullOnly : Set AxisZ := {X | ∀ i : ℤ, ∀ l : ℕ, X.2 (i,false) l = 0}

lemma fullOnly_meas : MeasurableSet fullOnly := by
  simp only [fullOnly,ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun measurable_snd.eval.eval measurable_const

lemma channel (n : Counts) (i : ℤ) (e : Bool) (t : Time) :
    (Anchor.axis n).2 (i,e) t = if e then (n i t:ℤ) else 0 := by
  cases e <;> simp [Anchor.axis,Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,
    Cell.splitCount,Cell.hits,full]

lemma fullOnly_of (he : X.2 = (Anchor.axis n).2) : X ∈ fullOnly := by
  intro i l
  rw [he,channel]
  rfl

lemma count_axis (he : X.2 = (Anchor.axis n).2) : count X.2 = n := by
  funext i t
  simp [count,he,channel]

lemma regular_axis (hy : RegularAxis Y) (he : Y.2 = (Anchor.axis m).2) : regular m := by
  obtain ⟨n₁,n₂,b₁,b₂,_,hn,h⟩ := hy
  have hc : m = n₂ := (count_axis he).symm.trans
    ((congrArg count (congrArg Prod.snd h)).trans (count_store hn b₂))
  exact hc.symm ▸ hn

/-- The draw only reads the translated band inside the supplied rectangle. -/
def extra (T : Time) (z : Point) (r : ℝ) (read : Reader) (k : Request → Rule)
    (q : Request) (w : Counts × Seeds Unit) : Counts :=
  let d := draw read k (Common.single q) (source (z.1-T)) (restore T z r w.1) w.2
  fun i t => (increment (z.1-T,0) (d ()) false (i,true) t).toNat

private def insertions (o : Origin) (c : Code) : Counts :=
  fun i t => (increment o c false (i,true) t).toNat

private lemma insertions_meas (o : Origin) : Measurable (insertions o) := by
  unfold insertions
  refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
  have h : Measurable (fun c : Code => increment o c false (i,true) t) :=
    (inc_joint false (i,true) t).comp (measurable_prodMk_left (x := o))
  exact (measurable_of_countable Int.toNat).comp h

lemma extra_meas (T : Time) (z : Point) (r : ℝ) (hs : Sampling read k (Common.single q)) :
    Measurable (extra T z r read k q) := by
  let E (w : Counts × Seeds Unit) := (source (z.1-T),restore T z r w.1,w.2)
  have hm : Measurable E :=
    measurable_const.prodMk (((restore_meas T z r).comp measurable_fst).prodMk measurable_snd)
  let D (w : Counts × Seeds Unit) := draw read k (Common.single q) (E w).1 (E w).2.1 (E w).2.2
  have hd : Measurable D := hs.1.comp hm
  have h : Measurable (fun w => D w ()) := hd.eval
  change Measurable (insertions (z.1-T,0) ∘ (fun w => D w ()))
  exact (insertions_meas _).comp h

private lemma inc_mono (o : Origin) (d : Code) (j : Cell.Tag) {t t' : Time} (ht : t ≤ t') :
    increment o d false j t ≤ increment o d false j t' := by
  unfold increment
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Bool.false_eq_true,↓reduceIte] at hi ⊢
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.trans (NNReal.coe_le_coe.mpr ht)⟩

lemma output_eq (hw : Window T z r W n X) (he : X.2 = (Anchor.axis n).2)
    (hr : Extraction read) (hs : q.band.span = b)
    (hj : (q.band.sites : Set ℤ) = siteWindow z.2 W)
    (hb : 0 < b) (ht : b ≤ r/2) (hW : 4 ≤ W)
    (ha : Common.actual read k q (z.1-T) (X,s) ∈ fullOnly) :
    (Common.actual read k q (z.1-T) (X,s)).2 =
      (Anchor.axis (n + extra T z r read k q (clip T z r W n,s))).2 := by
  let o : Origin := (z.1-T,0)
  let d := draw read k (Common.single q) (source (z.1-T)) X s ()
  have hh (i : ℤ) (e : Bool) (t : Time) :
      (Common.actual read k q (z.1-T) (X,s)).2 (i,e) t =
        (Anchor.axis n).2 (i,e) t + increment o d false (i,e) t := by
    simp only [Common.actual,changed,Insertion.update,Finset.univ_unique,Finset.sum_singleton,he]
    rfl
  funext ⟨i,e⟩ t
  rw [hh,channel,channel]
  cases e
  · obtain ⟨l,hl⟩ := exists_nat_ge t
    have h0 := ha i l
    rw [hh,channel] at h0
    have hu := inc_mono o d (i,false) hl
    have hn : 0 ≤ increment o d false (i,false) t := by unfold increment; positivity
    simp only [Bool.false_eq_true,↓reduceIte] at h0 ⊢
    omega
  · have hd : draw read k (Common.single q) (source (z.1-T)) (restore T z r (clip T z r W n)) s () = d := by
      unfold d draw
      rw [show Common.single q () = q from rfl,show source (z.1-T) () = (z.1-T,0) from rfl,
        hw.read hr hs hj hb ht hW]
    simp only [↓reduceIte,Pi.add_apply,extra,hd,Nat.cast_add]
    change _ + increment o d false (i,true) t =
      _ + ((increment o d false (i,true) t).toNat:ℤ)
    rw [Int.toNat_of_nonneg (by unfold increment; positivity)]

lemma adds {d : Unit → Code} (hn : regular n) (hm : regular m)
    (he : X.2 = (Anchor.axis n).2)
    (hy : (update (source (z.1-T)) Finset.univ X d).2 = (Anchor.axis m).2)
    (hs : q.band.span = b) (hj : (q.band.sites : Set ℤ) = siteWindow z.2 W)
    (hc : Correct read (Common.single q) (source (z.1-T)) Finset.univ X d) : Adds T z b W n m := by
  obtain ⟨_,_,_,_,_,bound,eq,_⟩ := hc
  have rel (i : ℤ) (t : Time) :
      ring m i t ↔ ring n i t ∨ ∃ j ∈ (Finset.univ : Finset Unit),
        Added (source (z.1-T) j) (d j) (-(t:ℝ)) (i,true) := by
    have h := eq (-(t:ℝ)) (i,true)
    have hl {A : AxisZ} {l : Counts} (a : A.2 = (Anchor.axis l).2) (h : regular l) :
        Launch A (-(t:ℝ)) (i,true) ↔ ring l i t := by
      rw [show Launch A (-(t:ℝ)) (i,true) ↔ Launch (Anchor.axis l) (-(t:ℝ)) (i,true) by
        simp only [Launch,ite_eq_right (show ¬0 < -(t:ℝ) from not_lt.mpr (neg_nonpos.mpr t.2)),a],launch_pre h]
      simp
    exact (hl hy hm).symm.trans (h.trans (or_congr (hl he hn) Iff.rfl))
  refine ⟨fun i t h => (rel i t).mpr (.inl h),fun i t h h' => ?_⟩
  obtain ⟨j,hj',ha⟩ := ((rel i t).mp h).resolve_left h'
  obtain ⟨⟨hl,hu⟩,hi⟩ := (bound j hj' _ _ ha).2.1
  change z.1-(T:ℝ) < -(t:ℝ) at hl
  change -(t:ℝ) < z.1-T+q.band.span at hu
  change i-0 ∈ (q.band.sites : Set ℤ) at hi
  rw [hj,sub_zero] at hi
  exact ⟨⟨by linarith,by linarith⟩,hi⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
