/-
Le Chen. Square IV.2. The signed-time box in the centered history model. The physical box is
closed. The signed model uses different half-open conventions on the two halves, which agree
at quiet boundaries. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Splice
public import TetrominoDeposition.Sh.AnchorShells.View

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Shells.Selected Exchange
open Cell (AxisZ Copies Tag)
open Refill (Box)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : ℝ} {y : ℤ} {X Y : AxisZ}

def localLo (s : ℝ) (Q : Box) : ℝ := -patchHi Q - s

def localHi (s : ℝ) (Q : Box) : ℝ := -patchLo Q - s

def localSites (y : ℤ) (Q : Box) : Set ℤ := {i | i+y ∈ patchSites Q}

lemma local_order {Q : Box} (hr : 0 ≤ Q.r) (s : ℝ) : localLo s Q ≤ localHi s Q := by
  unfold localLo localHi patchHi patchLo
  linarith

lemma in_local {Q : Box} {i : ℤ} {u : Time} (he : (u:ℝ) = -(t+s))
    (hl : (u:ℝ) ≠ patchLo Q) (hr : (u:ℝ) ≠ patchHi Q) :
    (InSpan (localLo s Q) (localHi s Q) t ∧ i ∈ localSites y Q) ↔
      (i+y ∈ patchSites Q ∧ patchLo Q ≤ u ∧ (u:ℝ) ≤ patchHi Q) := by
  constructor
  · rintro ⟨h,hi⟩
    obtain ⟨h1,h2⟩ := h.mem
    unfold localLo at h1
    unfold localHi at h2
    exact ⟨hi,by linarith only [h2,he],by linarith only [h1,he]⟩
  · rintro ⟨hi,ha,hb⟩
    refine ⟨inSpan_of ⟨?_,?_⟩,hi⟩
    · unfold localLo
      linarith only [hb.lt_of_ne hr,he]
    · unfold localHi
      linarith only [ha.lt_of_ne hl.symm,he]

/-- Quietness is needed for the two supplied samples only. Every
admissible reconstruction has the same launch field. -/
lemma fill_view {Q : Box} {m n f : Counts}
    (hr : 0 ≤ Q.r) (hn : regular n) (hf : regular f)
    (ln : QuietAt n (patchLo Q)) (rn : QuietAt n (patchHi Q))
    (lf : QuietAt f (patchLo Q)) (rf : QuietAt f (patchHi Q))
    (hx : View s y X n) (hy : View s y Y f) (hs : Safe X Y)
    (hm : Q.Filled n f m) :
    View s y (fillBox (localLo s Q) (localHi s Q) (localSites y Q) X Y) m := by
  intro t i e ht
  let u := (-(t+s)).toNNReal
  have he : (u:ℝ) = -(t+s) := Real.coe_toNNReal _ (neg_nonneg.mpr ht)
  have et : t+s = -(u:ℝ) := by rw [he,neg_neg]
  rw [fill_launch (local_order hr s) _ hs,hy t i e ht,hx t i e ht,et,
    Anchor.launch_pre hf,Anchor.launch_pre hn,Anchor.launch_pre hm.1.1,hm.2,physical_box]
  rcases eq_or_ne (u:ℝ) (patchLo Q) with hl|hl
  · simp only [ln u hl (i+y),lf u hl (i+y),ite_self]
  rcases eq_or_ne (u:ℝ) (patchHi Q) with hu|hu
  · simp only [rn u hu (i+y),rf u hu (i+y),ite_self]
  have hloc : (InSpan (localLo s Q) (localHi s Q) t ∧ (i,e).1 ∈ localSites y Q) ↔
      (i+y ∈ patchSites Q ∧ patchLo Q ≤ u ∧ (u:ℝ) ≤ patchHi Q) := in_local he hl hu
  by_cases h : InSpan (localLo s Q) (localHi s Q) t ∧ (i,e).1 ∈ localSites y Q
  · rw [ite_eq_left h,ite_eq_left (hloc.mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt hloc.mpr h)]

end TetrominoDeposition.Sh.AnchorShell
