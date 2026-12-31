/- Le Chen. Square V.3. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorMidpointTarget
public import TetrominoDeposition.Sh.PanelLayers.Law
public import TetrominoDeposition.Shells.Interior.SepCount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Midpoint
open Diameter (Script readSet readSet_meas readHistory read_start read_finish read_site
  readHistory_iff readHistory_valid layer_const)

def hist (a t : ℝ) (n : Counts) (i : Script) :=
  readHistory (before a) (after (a+t)) i (axis n)

def valid (a t : ℝ) (n : Counts) (i : Script) :=
  axis n ∈ readSet (before a) (after (a+t)) i

def accepts (a t : ℝ) (z : ℤ) (r b : ℝ) (n : Counts) (i : Script) :=
  valid a t n i ∧ (hist a t n i).start ∈ siteWindow z r ∧
    (hist a t n i).finish ∈ siteWindow z r ∧
    ∀ j, valid a t n j → (hist a t n j).start = (hist a t n i).start →
      (hist a t n j).finish = (hist a t n i).finish →
      (j.2.length:ℝ) ≤ i.2.length + b

def seen (a t : ℝ) (z : ℤ) (r b : ℝ) (n : Counts) : Set ℤ :=
  {x | ∃ i, accepts a t z r b n i ∧ (hist a t n i).site (before (a+t/2)) = x}

variable {a t r b : ℝ} {z x : ℤ} {n : Counts}

lemma mem_seen (hn : good n) : x ∈ seen a t z r b n ↔
    ∃ p, Bands.EligibleMid a t z r b n p ∧ p.site (before (a+t/2)) = x := by
  have h := axis_regular hn.1
  constructor
  · rintro ⟨i,⟨hv,hx,hy,hm⟩,he⟩
    refine ⟨hist a t n i,⟨⟨readHistory_valid h hv,?_⟩,hx,hy⟩,he⟩
    intro q hq h₁ h₂
    obtain ⟨j,hj,rfl⟩ := (readHistory_iff h).mp hq
    simpa [hist,pay,readHistory] using hm j hj h₁ h₂
  · rintro ⟨p,⟨⟨hp,hm⟩,hx,hy⟩,he⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff h).mp hp
    refine ⟨i,⟨hi,hx,hy,?_⟩,he⟩
    intro j hj h₁ h₂
    simpa [pay,readHistory] using hm _ (readHistory_valid h hj) h₁ h₂

lemma seen_meas (a t : ℝ) (z : ℤ) (r b : ℝ) (x : ℤ) :
    MeasurableSet {n | x ∈ seen a t z r b n} := by
  have hv (i : Script) : MeasurableSet {n | valid a t n i} := axis_meas (readSet_meas _ _ _)
  have hs (i : Script) : Measurable (fun n => (hist a t n i).start) :=
    (read_start _ _ i).comp axis_meas
  have hf (i : Script) : Measurable (fun n => (hist a t n i).finish) :=
    (read_finish _ _ i).comp axis_meas
  have hw := (Set.to_countable (siteWindow z r)).measurableSet
  have ha (i : Script) : MeasurableSet {n | accepts a t z r b n i} :=
    (hv i).inter ((hs i hw).inter ((hf i hw).inter (test_forall fun j =>
      test_imp (hv j) (test_imp (measurableSet_eq_fun (hs j) (hs i))
        (test_imp (measurableSet_eq_fun (hf j) (hf i)) (test_const ((j.2.length:ℝ) ≤ i.2.length + b)))))))
  have hi (i : Script) : Measurable (fun n => (hist a t n i).site (before (a+t/2))) :=
    (read_site _ _ i (layer_const _)).comp axis_meas
  exact test_exists fun i => (ha i).inter (measurableSet_eq_fun (hi i) measurable_const)

lemma cover_meas (a t : ℝ) (z : ℤ) (r b : ℝ) (k : ℕ) (h : ℝ) :
    MeasurableSet {n | Interior.Covered k h (seen a t z r b n)} :=
  test_exists fun _ => test_forall fun i => test_imp (seen_meas a t z r b i) (test_const _)

lemma sub {r' b' : ℝ} (hr : r ≤ r') (hb : b ≤ b') :
    seen a t z r b n ⊆ seen a t z r' b' n := by
  rintro _ ⟨i,⟨hi,hx,hy,hm⟩,he⟩
  exact ⟨i,⟨hi,le_trans hx hr,le_trans hy hr,
    fun j hj h₁ h₂ => (hm j hj h₁ h₂).trans (by gcongr)⟩,he⟩

end Midpoint

end TetrominoDeposition.Sh.AnchorCylinder
