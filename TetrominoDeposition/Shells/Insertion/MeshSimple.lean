/-
Le Chen. S6 insertion. Detect two simultaneous increases without assuming regularity of the
output. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.MeshTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Cell (RecordZ)

variable {x : RecordZ} {t : Time} {z w : Tag} {i j : ℤ}

private lemma mesh_crossing (hm : Monotone (x z)) (hi : i < x z t)
    (hu : ∀ s < t, x z s ≤ i) (r : ℚ) : meshProbe x z i r ↔ t ≤ (r:ℝ).toNNReal :=
  ⟨fun h => le_of_not_gt fun hs => not_lt_of_ge (hu _ hs) h,fun h => hi.trans_le (hm h)⟩

private lemma mesh_coincident (hs : MeshSimple x) (hm : ∀ a, Monotone (x a)) (ht : 0 < t)
    (hi : i < x z t) (hu : ∀ s < t, x z s ≤ i) (hj : j < x w t)
    (hv : ∀ s < t, x w s ≤ j) : z = w ∧ i = j := by
  obtain ⟨q,hq⟩ := exists_rat_gt (t:ℝ)
  have h := mesh_crossing (hm z) hi hu
  have h' := mesh_crossing (hm w) hj hv
  exact hs z w i j q (hu _ ht) (hv _ ht)
    ((h q).mpr (by simpa using Real.toNNReal_mono hq.le))
    (fun r => (h r).trans (h' r).symm)

lemma mesh_collision (hs : MeshSimple x) (hm : ∀ a, Monotone (x a)) (ht : 0 < t)
    (hz : ∀ s < t, x z s < x z t) (hw : ∀ s < t, x w s < x w t)
    (hd : z = w → ∀ s < t, x z s + 1 < x z t) : False := by
  have h₁ (s) (h : s < t) : x z s ≤ x z t - 1 := by have := hz s h; omega
  have h₂ (s) (h : s < t) : x w s ≤ x w t - 1 := by have := hw s h; omega
  have he := (mesh_coincident hs hm ht (by omega) h₁ (by omega) h₂).1
  have h₃ (s) (h : s < t) : x z s ≤ x z t - 2 := by have := hd he s h; omega
  have hh := (mesh_coincident hs hm ht (by omega) h₁ (by omega) h₃).2
  omega

end TetrominoDeposition.Shells.Insertion
