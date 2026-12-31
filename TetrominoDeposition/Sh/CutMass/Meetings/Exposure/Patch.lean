/- Le Chen. V.1. An independent complement on every fixed trace. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Order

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

variable {m n : ℕ} {T a t L v W H : ℝ} {A : Sources} {right : Bool}
  {c : Fin m → Layer} {b : Fin m → ℤ} {B E F : Set AxisZ}
  {D : Fin n → Finset ℤ} {x y f : RecordZ}
  {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

lemma positive (ha : 0 ≤ a) (hE : Reads (fun X => ∃ p, passes v a t W H c b X p) E) :
    PositiveHalf E := by
  intro x y f hx hy hf
  have hs : slab a t (x,y) = slab a t (x,f) := by
    have h (s : ℝ) (hl : before a ≤ before s) (z : Tag) :
        Launch (x,y) s z ↔ Launch (x,f) s z := by
      rcases (ha.trans (show a ≤ s from Prod.Lex.monotone_fst _ _ hl)).eq_or_lt with h|h
      · rw [← h]
        exact iff_of_false (zero_quiet _ _) (zero_quiet _ _)
      · simp only [Launch,ite_eq_left h]
    funext p
    exact propext ⟨fun hp => splice_persist hp (fun s hl _ _ => h s hl _),
      fun hp => splice_persist hp (fun s hl _ _ => (h s hl _).symm)⟩
  rw [hE.2 _ (hx.axis hy),hE.2 _ (hx.axis hf)]
  simp only [passes,hs]

lemma retain (hs : SafePair x y) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hx : ∀ z, ¬ HalfJump x a.toNNReal z) (hy : ∀ z, ¬ HalfJump y a.toNNReal z)
    (hL : 0 ≤ L) {p : History} (hp : passes v a t W H c b (x,f) p)
    (ho : ∀ u ∈ Ioc a (a+t), OffTrace a L D u (p.site (before u)))
    (hE : Reads (fun X => ∃ p, passes v a t W H c b X p) E) :
    ((swapBand a L D (x,y)).2,f) ∈ E := by
  classical
  obtain ⟨h,_,hk⟩ := safe_swapBand hs ha hL D
  refine (hE.2 _ (h.2.1.axis hf)).mpr ⟨p,splice_persist hp.1 ?_,hp.2⟩
  intro u hu hv e
  have hl : a ≤ u := Prod.Lex.monotone_fst _ _ hu
  have hr : u ≤ a+t := Prod.Lex.monotone_fst _ _ hv
  rcases (ha.trans hl).eq_or_lt with he | hpos
  · rw [← he]
    exact iff_of_false (zero_quiet _ _) (zero_quiet _ _)
  rw [half_launch hpos,half_launch hpos,hk,Real.coe_toNNReal _ hpos.le]
  rcases hl.eq_or_lt with he | hh
  · subst u
    split
    · rfl
    · exact iff_of_false (hx _) (hy _)
  · rw [ite_eq_left (ho u ⟨hh,hr⟩)]

/-- At a fixed resolution each script of visited sets has at most one label.
On exceptional nonregular records, keep the intersection explicitly. -/
lemma pattern_sum (h : MarkedClocks α P N β) (ha : 0 ≤ a) (hT : a+t ≤ T)
    (hL : 0 ≤ L) (ht : (n:ℝ)*L = t)
    {C : (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ i, Reads (pattern T A right c b a L i) (C i)) (hB : MeasurableSet B) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    ∑' i, μ (B ∩ C i) ≤ μ B := by
  have hg : MeasurePreserving (stored N β) P (P.map (stored N β)) := ⟨Cell.stored_meas h,rfl⟩
  refine patch_tsum (hg.prod hg) B hB (fun i => B ∩ C i) (fun i => hB.inter (hc i).1)
    (fun _ => inter_subset_left) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (good_half_ae h)] with w hx hy i j hi hj
  obtain ⟨p,hp,_,hd⟩ := ((hc i).2 _ (hx.axis hy)).mp hi.2
  obtain ⟨q,hq,_,he⟩ := ((hc j).2 _ (hx.axis hy)).mp hj.2
  exact trace_unique hp.1.1 hq.1.1 (same_sites hp hq)
    (fun j => (trace_inside hL ht j).trans (inner_band ha hT)) hd he

lemma band_bound (h : MarkedClocks α P N β) (ha : 0 ≤ a) (hT : a+t ≤ T)
    (hL : 0 ≤ L) (ht : (n:ℝ)*L = t) (hfit : Fits a t c)
    (hE : Reads (fun X => ∃ p, passes v a t W H c b X p) E)
    (hB : Reads (sees T A right c b) B) {C : (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ i, Reads (pattern T A right c b a L i) (C i)) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    (μ.prod Q) (Alternate a L B E C) ≤ μ B * μ E := by
  dsimp only
  unfold Alternate
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun i =>
    fresh_product h ha hL (hB.1.inter (hc i).1) ?_ hE.1
      (positive ha hE) (test_up hfit hE)).trans ?_)
  · apply trace_down (D := i) (T := T) (A := A) (right := right) (c := c) (b := b)
    refine ⟨hB.1.inter (hc i).1,fun X hX => ?_⟩
    rw [mem_inter_iff,hB.2 X hX,(hc i).2 X hX]
    exact and_iff_right_of_imp fun ⟨q,hq,hl,_⟩ => ⟨q,hq,hl⟩
  · rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (pattern_sum h ha hT hL ht hc hB.1) bot_le

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
