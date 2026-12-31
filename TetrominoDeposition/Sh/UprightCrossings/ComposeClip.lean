/-
Le Chen. T:sh-order, I13e–g. D3. Restrict the clocks to the sites of the shared region.
At all times of interest this retains exactly the launches in that region. Book, Chapter 20.
Adapts Sh.AnchorCrossings.ComposeClip.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Shells.ClockLaw.Separate

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Function
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Upright.Crossing.Compose

open Shells Shells.Fresh
open Cell (RecordZ Tag)
open Shells.Diameter (Region)
open Shells.Lines (Clock Agree)

def mask (D : Set ℤ) (X : RecordZ) : RecordZ :=
  fun z => if z.1 ∈ D then X z else 0

private lemma mask_jump (D : Set ℤ) (X : RecordZ) (z : Tag) (t : ℝ≥0) :
    Jump (mask D X) z t ↔ z.1 ∈ D ∧ Jump X z t := by
  by_cases hz : z.1 ∈ D
  · simp [Jump,mask,hz]
  · simp only [Jump,mask,hz,ite_false,false_and,iff_false]
    exact fun h => (h.2 0 h.1).false

lemma mask_simple (D : Set ℤ) {X : RecordZ} (h : Half X) : Simple (mask D X) := by
  have hs := simple_of_half h
  refine ⟨fun z => ?_,fun z w t hz hw =>
    hs.apart _ _ _ ((mask_jump _ _ _ _).mp hz).2 ((mask_jump _ _ _ _).mp hw).2,
    fun z T => (hs.finite z T).subset fun t ht =>
      ⟨ht.1,((mask_jump _ _ _ _).mp ht.2).2⟩⟩
  unfold mask
  split
  · exact hs.channel _
  · exact simple_zero.channel z

private lemma mask_meas (D : Set ℤ) : Measurable (mask D) := by
  refine Measurable.of_eval fun z => ?_
  by_cases hz : z.1 ∈ D
  · simpa [mask,hz] using (measurable_pi_apply z : Measurable (fun X : RecordZ => X z))
  · simp only [mask,hz,ite_false]
    exact measurable_const

def clip (Q : Region) (X : Clock) : Clock :=
  ⟨(mask Q.sites X.1.1, mask Q.sites X.1.2), regular_iff.mpr
    ⟨(mask_simple _ (regular_iff.mp X.2).1).half,(mask_simple _ (regular_iff.mp X.2).2).half⟩⟩

lemma clip_meas (Q : Region) : Measurable (clip Q) :=
  measurable_comap_iff.mpr (((mask_meas Q.sites).prodMap (mask_meas Q.sites)).comp
    measurable_subtypeVal)

lemma clip_launch (Q : Region) (X : Clock) (t : ℝ) (z : Tag) :
    Launch (clip Q X).1 t z ↔ z.1 ∈ Q.sites ∧ Launch X.1 t z := by
  rw [launch_jump (clip Q X).2,launch_jump X.2]
  split_ifs <;> exact mask_jump _ _ _ _

lemma agree_clip (Q : Region) (X : Clock) : Agree Q X.1 (clip Q X).1 :=
  fun t _ z hz => by rw [clip_launch,and_iff_right hz]

lemma clip_agree {Q : Region} {X Y : Clock} (h : Agree Q X.1 Y.1) :
    Agree (Region.mk Q.lo Q.hi univ) (clip Q X).1 (clip Q Y).1 := by
  intro t ht z _
  rw [clip_launch,clip_launch]
  exact and_congr_right fun hz => h t ht z hz

end TetrominoDeposition.Sh.Upright.Crossing.Compose
