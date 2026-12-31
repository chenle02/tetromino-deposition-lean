/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowSpacingTarget
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {E : Type} [DecidableEq E] {f : E → Bool} {A B W : List E}

def merges : List E → List E → Finset (List E)
  | [], B => {B}
  | a::A, [] => {a::A}
  | a::A, b::B => (merges A (b::B)).image (a :: ·) ∪ (merges (a::A) B).image (b :: ·)
termination_by A B => A.length+B.length
decreasing_by all_goals simp

lemma merges_left (B : List E) : merges [] B = {B} := by rw [merges]

lemma merges_right (A : List E) : merges A [] = {A} := by cases A <;> rw [merges]

lemma merges_cons {a b : E} :
    W ∈ merges (a::A) (b::B) ↔
      (∃ w ∈ merges A (b::B), a::w = W) ∨
      (∃ w ∈ merges (a::A) B, b::w = W) := by
  rw [merges,Finset.mem_union,Finset.mem_image,Finset.mem_image]

lemma merged_split (ha : ∀ x ∈ A, f x = true) (hb : ∀ x ∈ B, f x = false)
    (hw : W ∈ merges A B) : W.filter f = A ∧ W.filter (fun z => !(f z)) = B := by
  induction A generalizing W B with
  | nil =>
    rw [merges_left,Finset.mem_singleton] at hw
    subst W
    induction B with
    | nil => simp
    | cons b B ih =>
      have hg := ih (fun _ h => hb _ (List.mem_cons_of_mem _ h))
      simp [hb b (by simp),hg.1,hg.2]
  | cons a A ih =>
    induction B generalizing W with
    | nil =>
      rw [merges_right,Finset.mem_singleton] at hw
      subst W
      have hg := ih (fun _ h => ha _ (List.mem_cons_of_mem _ h))
        (B:=[]) (by simp) (W:=A) (by simp [merges_right])
      simp [ha a (by simp),hg.1,hg.2]
    | cons b B jh =>
      rcases merges_cons.mp hw with ⟨w,h,rfl⟩|⟨w,h,rfl⟩
      · have hg := ih (fun _ hx => ha _ (List.mem_cons_of_mem _ hx)) hb h
        simp [ha a (by simp),hg.1,hg.2]
      · have hg := jh (fun _ hx => hb _ (List.mem_cons_of_mem _ hx)) h
        simp [hb b (by simp),hg.1,hg.2]

end Competition

end TetrominoDeposition.Cell
