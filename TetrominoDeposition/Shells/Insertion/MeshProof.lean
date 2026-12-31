/-
Le Chen. S6 insertion. A simple output excludes collisions at all nonzero added times. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.MeshSimple
public import TetrominoDeposition.Shells.Insertion.MeshDelta

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Split (side dir launch_side)
open Selected (HalfJump)

variable {I : Type} {o : I → Origin} {J : Finset I} {X : AxisZ} {d : I → Code}
  {e : Bool} {z : Tag} {s : Time} {t : ℝ} {i : I}

private lemma mesh_old_jump (hx : RegularAxis X) (ht : 0 < dir e t) (hz : Launch X t z)
    (hs : s < (dir e t).toNNReal) :
    side X e z s < side X e z (dir e t).toNNReal := by
  have hh := (launch_side ht X z).mp hz
  have h := (Diameter.streams_regular hx e z.2 z.1).2.1
  rw [← mesh_stream hx,← mesh_stream hx]
  exact Int.ofNat_lt.mpr ((h.le_leftLim hs).trans_lt hh.2)

private lemma mesh_new_jump (hx : RegularAxis X) (ht : 0 < dir e t)
    (hi : i ∈ J) (hz : Added (o i) (d i) t z) (hs : s < (dir e t).toNNReal) :
    side (update o J X d) e z s < side (update o J X d) e z (dir e t).toNNReal :=
  sub_pos.mp ((sub_nonneg.mpr (mesh_mono hx e z hs.le)).trans_lt (mesh_one X ht hi hz hs))

private lemma mesh_simple_side (hx : RegularAxis X) (hs : SimpleCounts (update o J X d))
    (hi : i ∈ J) (ht : 0 < dir e t) (hz : Added (o i) (d i) t z) :
    (∀ w, ¬ Launch X t w) ∧ ∀ j ∈ J, ∀ w, Added (o j) (d j) t w → i = j := by
  have hm := mesh_update_mono hx o J d e
  have hp : 0 < (dir e t).toNNReal := Real.toNNReal_pos.mpr ht
  have h : ∀ u < (dir e t).toNNReal, side (update o J X d) e z u <
      side (update o J X d) e z (dir e t).toNNReal :=
    fun _ hu => mesh_new_jump hx ht hi hz hu
  constructor
  · intro w hw
    refine mesh_collision (w := w) (hs e) hm hp h ?_ ?_
    · intro u hu
      exact sub_pos.mp ((sub_pos.mpr (mesh_old_jump hx ht hw hu)).trans_le
        (mesh_update_le X o J d e w hu.le))
    · rintro rfl u hu
      have h₁ := mesh_old_jump hx ht hw hu
      have h₂ := mesh_one X ht hi hz hu
      dsimp only at h₂
      omega
  · intro j hj w hw
    by_contra hne
    refine mesh_collision (w := w) (hs e) hm hp h ?_ ?_
    · exact fun _ hu => mesh_new_jump hx ht hj hw hu
    · rintro rfl u hu
      exact mesh_two hx ht hi hz hj hw hne hu

lemma simple_update (hx : RegularAxis X) (hs : SimpleCounts (update o J X d))
    (hi : i ∈ J) (ht : t ≠ 0) (hz : Added (o i) (d i) t z) :
    (∀ w, ¬ Launch X t w) ∧ ∀ j ∈ J, ∀ w, Added (o j) (d j) t w → i = j := by
  rcases ht.lt_or_gt with h|h
  · exact mesh_simple_side (e := false) hx hs hi (neg_pos.mpr h) hz
  · exact mesh_simple_side (e := true) hx hs hi h hz

end TetrominoDeposition.Shells.Insertion
