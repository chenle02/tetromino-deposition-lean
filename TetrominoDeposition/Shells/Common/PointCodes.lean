/-
Le Chen. Append a code entry by adding exactly one half-record point. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PointDef
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)
open Insertion

private lemma point_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((Finset.range (n+1)).filter P).card : ℤ) =
      ((Finset.range n).filter P).card + if P n then (1:ℤ) else 0 := by
  rw [Finset.range_add_one,Finset.filter_insert]
  have hn : n ∉ (Finset.range n).filter P := by simp
  split
  · rw [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
  · rw [add_zero]

lemma point_increment (u : ℝ) (n : ℕ) (f : ℕ → Point) (e : Bool) (z : Tag) (s : Time) :
    increment (u,0) (n+1,f) e z s =
      increment (u,0) (n,f) e z s +
        pointTerm (if e then u+(f n).1 else -(u+(f n).1)) (f n).2 z s := by
  cases e <;> simp [increment,point_card,pointTerm]

lemma plant_count (u : ℝ) (d : Code) (X : AxisZ) :
    plant u d X = (fun z s => X.1 z s + increment (u,0) d true z s,
      fun z s => X.2 z s + increment (u,0) d false z s) := by
  simp only [plant,Insertion.update,Fintype.sum_unique,source]

lemma plant_zero (u : ℝ) (f : ℕ → Point) (X : AxisZ) : plant u (0,f) X = X := by
  simp [plant_count,increment]

lemma plant_succ (u : ℝ) (n : ℕ) (f : ℕ → Point) (X : AxisZ) :
    plant u (n+1,f) X = pointStep (u+(f n).1) (f n).2 (plant u (n,f) X) := by
  apply Prod.ext <;> funext z s <;>
    simp [plant_count,point_increment,pointStep,pointHalf,add_assoc]

lemma point_added {u t : ℝ} {n : ℕ} {f : ℕ → Point} {z : Tag} :
    Added (u,0) (n,f) t z ↔ ∃ i < n, t = u+(f i).1 ∧ z = (f i).2 := by
  constructor
  · rintro ⟨i,hi,he⟩
    refine ⟨i,hi,?_⟩
    change f i = (t-u,z.1-0,z.2) at he
    rw [he]
    exact ⟨by change t = u+(t-u); abel,by simp⟩
  · rintro ⟨i,hi,rfl,rfl⟩
    refine ⟨i,hi,?_⟩
    simp

end TetrominoDeposition.Shells.Common
