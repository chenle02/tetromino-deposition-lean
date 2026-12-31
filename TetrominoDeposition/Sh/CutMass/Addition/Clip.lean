/-
Le Chen. A3, Chapter 20. Recover the insertion record and the good-input test from clipped
counts. Clipping measurability follows Sh/CutMass/Packed/Local.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.PartsTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Mix.LocalMotion.Cut
public import TetrominoDeposition.Shells.Insertion.SplitExterior
public import TetrominoDeposition.Shells.Common.Change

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

open Shells.Insertion (Extraction Inside Reader Request)
open Anchor (axis axis_regular launch_pre)
open Mix.LocalMotion

variable {T : Time} {z : Point} {r W b : ℝ} {n : Counts} {X : AxisZ}

/-- Put a clipped sample back at its original physical times. -/
def restore (T : Time) (z : Point) (r : ℝ) (n : Counts) : AxisZ :=
  axis fun i t => n i (t - (T - (z.1+r).toNNReal))

lemma restore_meas (T : Time) (z : Point) (r : ℝ) : Measurable (restore T z r) := by
  refine Anchor.axis_meas.comp (Measurable.of_eval fun _ => Measurable.of_eval fun _ => ?_)
  exact (show Measurable (id : Counts → Counts) from measurable_id).eval.eval

lemma clip_meas (T : Time) (z : Point) (r W : ℝ) : Measurable (clip T z r W) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
  unfold clip
  split <;> fun_prop

lemma restore_eq (T : Time) (z : Point) (r W : ℝ) (n : Counts) :
    restore T z r (clip T z r W n) =
      axis (cutCounts (siteWindow z.2 (4*W)) (T - (z.1+r).toNNReal) (T-z.1.toNNReal) n) := by
  unfold restore
  congr 1
  funext i t
  by_cases hi : i ∈ siteWindow z.2 (4*W)
  · rw [cutCounts_in hi]
    change |(i:ℝ)-z.2| ≤ 4*W at hi
    simp only [clip,ite_eq_left hi,Mix.clampTime,add_tsub_eq_max]
  · rw [cutCounts_out hi]
    change ¬ |(i:ℝ)-z.2| ≤ 4*W at hi
    simp only [clip,ite_eq_right hi]

/-- A box ending at time zero is included. The lower physical endpoint
is excluded by clipping and is quiet almost surely. -/
structure Window (T : Time) (z : Point) (r W : ℝ) (n : Counts) (X : AxisZ) : Prop where
  old : RegularAxis X
  cut : RegularAxis (restore T z r (clip T z r W n))
  same : ∀ t ∈ Icc (z.1-T) (z.1-T+r), ∀ i : Cell.Tag, i.1 ∈ siteWindow z.2 (4*W) →
    (Launch X t i ↔ Launch (restore T z r (clip T z r W n)) t i)

lemma window (hr : 0 < r) (hz : 0 ≤ z.1) (ht : z.1+r ≤ T)
    (hn : regular n) (hx : RegularAxis X) (he : X.2 = (axis n).2)
    (hq : ∀ i, ¬ Launch X (z.1-T+r) i) : Window T z r W n X := by
  let A := T - (z.1+r).toNNReal
  let B := T - z.1.toNNReal
  have ha : (A:ℝ) = T - (z.1+r) := by
    unfold A
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr ht),
      Real.coe_toNNReal _ (by linarith)]
  have hb : (B:ℝ) = T - z.1 := by
    unfold B
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (by linarith)),Real.coe_toNNReal _ hz]
  have hab : A ≤ B := NNReal.coe_le_coe.mp (by linarith)
  refine ⟨hx,by rw [restore_eq]; exact axis_regular (cut_regular hab hn),?_⟩
  intro t ht' i hi
  have h₀ : t ≤ 0 := by linarith [ht'.2]
  have hx' : Launch X t i ↔ Launch (axis n) t i := by
    simp only [Launch,ite_eq_right (not_lt.mpr h₀),he]
  rcases i with ⟨j,e⟩
  let v := (-t).toNNReal
  have hv : (v:ℝ) = -t := Real.coe_toNNReal _ (neg_nonneg.mpr h₀)
  rw [restore_eq,hx',show t = -(v:ℝ) by rw [hv,neg_neg],launch_pre hn,
    launch_pre (cut_regular hab hn),cut_ring hab hn]
  refine ⟨fun H => ⟨⟨hi,⟨?_,?_⟩,H.1⟩,H.2⟩,fun H => ⟨H.1.2.2,H.2⟩⟩
  · have hne : t ≠ z.1-T+r := by
      intro eq
      apply hq (j,e)
      rw [← eq,hx',show t = -(v:ℝ) by rw [hv,neg_neg],launch_pre hn]
      exact H
    exact NNReal.coe_lt_coe.mp (by linarith [ht'.2.lt_of_ne hne])
  · exact NNReal.coe_le_coe.mp (by linarith [ht'.1])

lemma Window.read {read : Reader} {q : Request}
    (hw : Window T z r W n X) (he : Extraction read)
    (hs : q.band.span = b) (hj : (q.band.sites : Set ℤ) = siteWindow z.2 W)
    (hb : 0 < b) (ht : b ≤ r/2) (hW : 4 ≤ W) :
    read q.band (z.1-T,0) X = read q.band (z.1-T,0) (restore T z r (clip T z r W n)) := by
  refine Insertion.Split.read_eq he (hs.symm ▸ hb) hw.old hw.cut ?_
  rintro t i ⟨⟨hl,hu⟩,hi⟩
  change t < z.1-T+q.band.span at hu
  change i.1-0 ∈ (q.band.sites : Set ℤ) at hi
  rw [hj,sub_zero] at hi
  exact hw.same t ⟨hl.le,by linarith⟩ i (le_trans (show |(i.1:ℝ)-z.2| ≤ W from hi) (show W ≤ 4*W by linarith))

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
