/-
Le Chen. Square IV.2. A closed, deterministic anchor box filled from one fresh record. Book,
Chapter 20. The almost sure statement is on the original product space, before any auxiliary
projection.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Clocks

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Shells.Selected Shells.HistoryJoin Exchange
open Refill (Box)
open Cell (RecordZ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n f : Counts}

/-- No launch at a fixed real time, also when it lies off the half axis. -/
def QuietAt (n : Counts) (u : ℝ) : Prop :=
  ∀ t : Time, (t:ℝ) = u → ∀ i, ¬ring n i t

lemma quiet_ae (h : Clocks P N) (u : ℝ) : ∀ᵐ w ∂P, QuietAt (N w) u := by
  have hq : ∀ᵐ w ∂P, ∀ i, ¬ring (N w) i u.toNNReal :=
    ae_all_iff.mpr fun i => Cell.quiet_at h i _
  filter_upwards [hq] with w hw t ht
  rwa [← ht,Real.toNNReal_coe] at hw

/-- A stored patch, before recovering the ordinary count process. -/
def splice (bs : List PatchCut) (x y : RecordZ) : RecordZ := (patchChain bs (x,y)).1

lemma splice_mp (h : Clocks P N) (bs : List PatchCut) :
    MeasurePreserving (fun w : Ω × Ω => splice bs (record N w.1) (record N w.2))
      (P.prod P) (halfLaw P N) := by
  have := half_prob h
  exact measurePreserving_fst.comp ((patchChain_law (marked h) bs).comp
    ((record_mp h).prod (record_mp h)))

lemma splice_good (h : Clocks P N) (bs : List PatchCut) :
    ∀ᵐ w ∂P.prod P, good (count (splice bs (record N w.1) (record N w.2))) :=
  count_good h (splice_mp h bs)
    ((safe_pair_ae (marked h)).mono fun _ hw => (safe_chain hw bs).1.1)

lemma splice_ring {x y : RecordZ} (h : SafePair x y) (bs : List PatchCut)
    (t : Time) (i : ℤ) :
    ring (count (splice bs x y)) i t ↔
      if patchFlip t i bs then ring (count y) i t else ring (count x) i t := by
  have hs := safe_chain h bs
  rw [splice,count_ring hs.1.1,count_ring h.1,count_ring h.2.1]
  by_cases he : patchFlip t i bs <;> simp only [hs.2.1,he,↓reduceIte]

def patchLo (Q : Box) : ℝ := Q.d.T - Q.b.1 - 6*Q.r
def patchHi (Q : Box) : ℝ := Q.d.T - Q.b.1 + 6*Q.r
def patchSites (Q : Box) : Set ℤ := {i | |(i : ℝ) - Q.b.2| ≤ Q.D*Q.W}
def cuts (Q : Box) := boxCuts (patchLo Q) (patchHi Q) (patchSites Q)

lemma physical_box (Q : Box) (i : ℤ) (t : Time) :
    Q.inside 0 ((Q.d.T : ℝ) - t) i ↔
      i ∈ patchSites Q ∧ patchLo Q ≤ t ∧ (t : ℝ) ≤ patchHi Q := by
  simp only [Refill.Box.inside,patchSites,patchLo,patchHi,mem_ofPred_eq,add_zero,abs_le]
  constructor
  · rintro ⟨⟨hl,hr⟩,hi⟩
    exact ⟨hi,by linarith,by linarith⟩
  · rintro ⟨hi,hl,hr⟩
    exact ⟨⟨by linarith,by linarith⟩,hi⟩

lemma splice_filled (Q : Box) (hr : 0 ≤ Q.r) (hn : regular n) (hf : regular f)
    (hs : SafePair (Cell.storeField (Cell.fieldOf n full)) (Cell.storeField (Cell.fieldOf f full)))
    (hnq : QuietAt n (patchLo Q)) (hfq : QuietAt f (patchLo Q))
    (hg : good (count (splice (cuts Q) (Cell.storeField (Cell.fieldOf n full))
      (Cell.storeField (Cell.fieldOf f full))))) :
    ∃ m, Q.Filled n f m := by
  refine ⟨_,hg,fun i t => ?_⟩
  rw [splice_ring hs,count_store hn,count_store hf,physical_box]
  by_cases ht : 0 < t
  · have hb : patchLo Q ≤ patchHi Q := by unfold patchLo patchHi; linarith
    rw [cuts,boxCuts_flip hb _ ht]
    rcases eq_or_ne (patchLo Q) (t:ℝ) with he|he
    · simp only [hnq t he.symm i,hfq t he.symm i,ite_self]
    · rw [show patchLo Q ≤ (t:ℝ) ↔ patchLo Q < (t:ℝ) from ⟨fun h => h.lt_of_ne he,le_of_lt⟩]
  · simp only [ring,ht,false_and,ite_self]

lemma no_ties (hn : regular n) (hf : regular f)
    (hs : SafePair (Cell.storeField (Cell.fieldOf n full)) (Cell.storeField (Cell.fieldOf f full)))
    {t : Time} {i k : ℤ} (ht : ring f k t) : ¬ring n i t :=
  fun h => hs.2.2 t _ _ ((full_jump hn t i).mpr h) ((full_jump hf t k).mpr ht)

/-- The given replacement is fresh even relative to original sites
outside the box. The same pair works for every fixed finite set of boxes. -/
theorem fresh_filled_ae (h : Clocks P N) (Q : Box) (hr : 0 ≤ Q.r) :
    ∀ᵐ w ∂P.prod P, Q.Fresh (N w.1) (N w.2) ∧ ∃ m, Q.Filled (N w.1) (N w.2) m := by
  have hq := (depth_and_good h).2.and (quiet_ae h (patchLo Q))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq,
    Measure.quasiMeasurePreserving_snd.ae hq,safe_pair_ae (marked h),splice_good h (cuts Q)]
    with w hx hy hs hg
  exact ⟨⟨hy.1,fun _ _ _ _ => no_ties hx.1.1 hy.1.1 hs⟩,
    splice_filled Q hr hx.1.1 hy.1.1 hs hx.2 hy.2 hg⟩

end TetrominoDeposition.Sh.AnchorShell
