/-
Le Chen. S6 insertion. Peel off one selected coordinate on a measurable rectangle. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Support
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

open Graphical (test_forall test_imp test_const)

variable {K : Type} {R : AxisZ → AxisZ} {C : K → AxisZ → Code}

def Replaces (R : AxisZ → AxisZ) (C : K → AxisZ → Code) (i : K)
    (X Y Z : AxisZ) : Prop :=
  R Z = R X ∧ C i Z = C i Y ∧ ∀ j, j ≠ i → C j Z = C j X

def rect (R : AxisZ → AxisZ) (C : K → AxisZ → Code)
    (A : Set AxisZ) (S : K → Set Code) (L : Finset K) : Set AxisZ :=
  {X | R X ∈ A ∧ ∀ i ∈ L, C i X ∈ S i}

lemma rect_meas [Fintype K] (hr : Measurable R) (hc : ∀ i, Measurable (C i))
    {A : Set AxisZ} {S : K → Set Code} (ha : MeasurableSet A)
    (hs : ∀ i, MeasurableSet (S i)) (L : Finset K) : MeasurableSet (rect R C A S L) :=
  (hr ha).inter (test_forall fun i =>
    test_imp (test_const (i ∈ L)) (hc i (hs i)))

lemma rect_replace [DecidableEq K] {X Y Z : AxisZ} {i : K} {L : Finset K}
    (hi : i ∉ L) (hh : Replaces R C i X Y Z) (A : Set AxisZ) (S : K → Set Code) :
    Z ∈ rect R C A S (insert i L) ↔ X ∈ rect R C A S L ∧ C i Y ∈ S i := by
  have he (j) (hj : j ∈ L) := hh.2.2 j (fun e => hi (e ▸ hj))
  constructor
  · rintro ⟨ha,hs⟩
    refine ⟨⟨hh.1 ▸ ha,fun j hj => ?_⟩,?_⟩
    · rw [← he j hj]
      exact hs _ (Finset.mem_insert_of_mem hj)
    · rw [← hh.2.1]
      exact hs _ (Finset.mem_insert_self _ _)
  · rintro ⟨⟨ha,hs⟩,hy⟩
    refine ⟨hh.1.symm ▸ ha,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [hh.2.1]
      exact hy
    · rw [he j hj]
      exact hs _ hj

end Split

end TetrominoDeposition.Shells.Insertion
