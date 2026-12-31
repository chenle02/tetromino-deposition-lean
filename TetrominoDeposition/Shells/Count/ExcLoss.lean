/-
Le Chen. Displacement at the inside layer of an exit step. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcPart
public import TetrominoDeposition.Shells.Count.ExcFrontier
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X : AxisZ} {v W L u b y : ℝ} {i j k : ℤ} {p : History}

def Loss (X : AxisZ) (v W L u b y : ℝ) : Prop :=
  ∀ q, Common.Segment u b y (3*W) X q →
    W ≤ |(q.displacement:ℝ)| → q.centered v ≤ -4*L

lemma near (hw : 2 ≤ W) (hi : i ∈ siteWindow y (W+1)) : i ∈ siteWindow y (3*W) := by
  change |(i:ℝ)-y| ≤ W+1 at hi
  change |(i:ℝ)-y| ≤ 3*W
  exact hi.trans (by linarith only [hw])

lemma wide (hw : 2 ≤ W) (hi : i ∈ siteWindow y (3*W)) : i ∈ siteWindow y (4*W) := by
  change |(i:ℝ)-y| ≤ 3*W at hi
  change |(i:ℝ)-y| ≤ 4*W
  exact hi.trans (by linarith only [hw])

lemma edge_distance (hw : 2 ≤ W) (hi : i ∈ siteWindow y (W+1))
    (hk : k ∉ siteWindow y (3*W)) (hs : |(k:ℝ)-j| ≤ 1) :
    W ≤ |(j:ℝ)-i| := by
  change |(i:ℝ)-y| ≤ W+1 at hi
  have he : 3*W < |(k:ℝ)-y| := lt_of_not_ge hk
  linarith only [he,hs,hi,hw,abs_sub_le (k:ℝ) j y,abs_sub_le (j:ℝ) i y]

lemma loss_left (hw : 2 ≤ W) (hd : Loss X v W L u b y)
    (hp : Portion X u b p) (hc : p.Confined none (siteWindow y (3*W)))
    (hi : p.start ∈ siteWindow y (W+1)) (hk : k ∉ siteWindow y (3*W))
    (hs : |(k:ℝ)-p.finish| ≤ 1) : p.centered v ≤ -4*L ∧ p.finish ∈ siteWindow y (4*W) := by
  refine ⟨hd p ⟨hp.1,hp.2.1,hp.2.2,hc⟩ ?_,wide hw ?_⟩
  · rw [History.displacement,Int.cast_sub]
    exact edge_distance hw hi hk hs
  · exact hc _ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩

lemma loss_right (h : Cutting X) (hw : 2 ≤ W) (hd : Loss X v W L u b y)
    (hp : Portion X u b p) (hc : p.Confined none (siteWindow y (3*W)))
    (hj : p.finish ∈ siteWindow y (W+1)) (hk : k ∉ siteWindow y (3*W))
    (hs : |(k:ℝ)-p.start| ≤ 1) : p.centered v ≤ -4*L ∧ p.start ∈ siteWindow y (4*W) := by
  refine ⟨hd p ⟨hp.1,hp.2.1,hp.2.2,hc⟩ ?_,wide hw ?_⟩
  · rw [History.displacement,Int.cast_sub,abs_sub_comm]
    exact edge_distance hw hj hk hs
  · rw [splice_start h hp.1]
    exact hc _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩

end Exc

end TetrominoDeposition.Shells.Count
