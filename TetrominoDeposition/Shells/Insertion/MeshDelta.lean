/-
Le Chen. S6 insertion. Lower bounds on the increase after one or two additions. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.MeshAdd
public import TetrominoDeposition.Shells.Insertion.MeshRegular
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Split (side dir)

variable {I : Type} {o : I → Origin} {J : Finset I} {X : AxisZ} {d : I → Code}
  {e : Bool} {z : Tag} {s : Time} {t : ℝ} {i j : I}

def meshIncrease (o : I → Origin) (d : I → Code) (e : Bool) (z : Tag) (s u : Time) (i : I) : ℤ :=
  increment (o i) (d i) e z u - increment (o i) (d i) e z s

lemma mesh_delta (o : I → Origin) (J : Finset I) (X : AxisZ) (d : I → Code)
    (e : Bool) (z : Tag) (s u : Time) :
    side (update o J X d) e z u - side (update o J X d) e z s =
      side X e z u - side X e z s + ∑ i ∈ J, meshIncrease o d e z s u i := by
  unfold meshIncrease
  rw [Finset.sum_sub_distrib]
  cases e <;> simp only [side,update,Bool.false_eq_true,ite_false,ite_true] <;> abel

lemma mesh_update_le (X : AxisZ) (o : I → Origin) (J : Finset I) (d : I → Code)
    (e : Bool) (z : Tag) {u : Time} (hs : s ≤ u) :
    side X e z u - side X e z s ≤ side (update o J X d) e z u - side (update o J X d) e z s := by
  rw [mesh_delta]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    sub_nonneg.mpr (mesh_incr_mono _ _ _ _ hs))

lemma mesh_update_mono (hx : RegularAxis X) (o : I → Origin) (J : Finset I) (d : I → Code)
    (e : Bool) (z : Tag) : Monotone (side (update o J X d) e z) := by
  intro s u h
  exact sub_nonneg.mp ((sub_nonneg.mpr (mesh_mono hx e z h)).trans (mesh_update_le X o J d e z h))

lemma mesh_one (X : AxisZ) (ht : 0 < dir e t) (hi : i ∈ J) (hz : Added (o i) (d i) t z)
    (hs : s < (dir e t).toNNReal) :
    let u := (dir e t).toNNReal
    side X e z u - side X e z s < side (update o J X d) e z u - side (update o J X d) e z s := by
  dsimp only
  rw [mesh_delta]
  have hp : 0 < meshIncrease o d e z s (dir e t).toNNReal i :=
    sub_pos.mpr (mesh_incr_strict ht hz hs)
  exact lt_add_of_pos_right _ (hp.trans_le
    (Finset.single_le_sum (f := meshIncrease o d e z s (dir e t).toNNReal)
      (fun _ _ => sub_nonneg.mpr (mesh_incr_mono _ _ _ _ hs.le)) hi))

lemma mesh_two (hx : RegularAxis X) (ht : 0 < dir e t) (hi : i ∈ J) (hz : Added (o i) (d i) t z)
    (hj : j ∈ J) (hw : Added (o j) (d j) t z) (hne : i ≠ j) (hs : s < (dir e t).toNNReal) :
    side (update o J X d) e z s + 1 < side (update o J X d) e z (dir e t).toNNReal := by
  classical
  let u := (dir e t).toNNReal
  let f := meshIncrease o d e z s u
  have hf (k) : 0 ≤ f k := sub_nonneg.mpr (mesh_incr_mono _ _ _ _ hs.le)
  have h₁ : 0 < f i := sub_pos.mpr (mesh_incr_strict ht hz hs)
  have h₂ : 0 < f j := sub_pos.mpr (mesh_incr_strict ht hw hs)
  have hsub : ({i,j} : Finset I) ⊆ J := by simp [Finset.insert_subset_iff,hi,hj]
  have hsum : ∑ k ∈ ({i,j} : Finset I), f k ≤ ∑ k ∈ J, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
  rw [Finset.sum_pair hne] at hsum
  have hd : side (update o J X d) e z u - side (update o J X d) e z s =
      side X e z u - side X e z s + ∑ k ∈ J, f k := mesh_delta _ _ _ _ _ _ _ _
  have hn : side X e z s ≤ side X e z u := mesh_mono hx e z hs.le
  change side (update o J X d) e z s + 1 < side (update o J X d) e z u
  omega

end TetrominoDeposition.Shells.Insertion
