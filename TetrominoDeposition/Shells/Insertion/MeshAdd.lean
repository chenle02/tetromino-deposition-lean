/-
Le Chen. S6 insertion. Each recorded addition raises the count strictly at its own duration.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.MeshTest
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Split (dir)

private def meshActive (o : Origin) (d : Code) (e : Bool) (z : Tag) (s : Time) : Finset ℕ :=
  (Finset.range d.1).filter fun i =>
    (o.2 + (d.2 i).2.1,(d.2 i).2.2) = z ∧
      0 < dir e (o.1 + (d.2 i).1) ∧ dir e (o.1 + (d.2 i).1) ≤ (s:ℝ)

private lemma mesh_count (o : Origin) (d : Code) (e : Bool) (z : Tag) (s : Time) :
    increment o d e z s = ((meshActive o d e z s).card : ℤ) := by
  cases e <;> simp [increment,meshActive,dir]

private lemma mesh_subset (o : Origin) (d : Code) (e : Bool) (z : Tag) {s u : Time} (hs : s ≤ u) :
    meshActive o d e z s ⊆ meshActive o d e z u := by
  intro i hi
  obtain ⟨h,hz,ht,hl⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h,hz,ht,hl.trans hs⟩

lemma mesh_incr_mono (o : Origin) (d : Code) (e : Bool) (z : Tag) :
    Monotone (increment o d e z) := by
  intro s u h
  rw [mesh_count,mesh_count]
  exact Int.ofNat_le.mpr (Finset.card_le_card (mesh_subset o d e z h))

lemma mesh_incr_strict {o : Origin} {d : Code} {e : Bool} {z : Tag} {s : Time} {t : ℝ}
    (ht : 0 < dir e t) (h : Added o d t z) (hs : s < (dir e t).toNNReal) :
    increment o d e z s < increment o d e z (dir e t).toNNReal := by
  obtain ⟨i,hi,he⟩ := h
  have hz : (o.2 + (d.2 i).2.1,(d.2 i).2.2) = z := by simp [he]
  have h₀ : o.1+(d.2 i).1 = t := by rw [he]; change o.1 + (t - o.1) = t; abel
  rw [mesh_count,mesh_count]
  refine Int.ofNat_lt.mpr (Finset.card_lt_card ⟨mesh_subset o d e z hs.le,?_⟩)
  intro h'
  have hm : i ∈ meshActive o d e z (dir e t).toNNReal := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hz,?_⟩
    rw [h₀,Real.coe_toNNReal _ ht.le]
    exact ⟨ht,le_rfl⟩
  have hl := (Finset.mem_filter.mp (h' hm)).2.2.2
  rw [h₀] at hl
  exact hs.not_ge (Real.toNNReal_le_iff_le_coe.mpr hl)

end TetrominoDeposition.Shells.Insertion
