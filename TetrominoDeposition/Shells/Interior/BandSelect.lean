/-
Le Chen. A countable disjoint choice preserving locality. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Graphical (test_forall test_imp test_const)

variable {a b : ℝ} {ι : Type} [Countable ι]

lemma cells_choose (A : ι → Set AxisZ) (h : ∀ i, LocalSet a b (A i)) :
    ∃ B, Cells a b B ∧ (∀ i, B i ⊆ A i) ∧ ∀ X, (∃ i, X ∈ A i) → ∃ i, X ∈ B i := by
  classical
  let := Encodable.ofCountable ι
  let B := fun i => {X | X ∈ A i ∧ ∀ j, Encodable.encode j < Encodable.encode i → X ∉ A j}
  have hm (i) : LocalSet a b (B i) := by
    refine ⟨(h i).1.inter (test_forall fun j => test_imp
      (test_const (Encodable.encode j < Encodable.encode i)) (h j).1.compl),?_⟩
    intro X Y hX hY hs
    have he (j) : (X ∈ A j) = (Y ∈ A j) := (h j).2 X Y hX hY hs
    change (X ∈ B i) = (Y ∈ B i)
    simp only [B,mem_ofPred_eq,he]
  refine ⟨B,⟨hm,?_⟩,fun _ _ hx => hx.1,?_⟩
  · intro X _ i j hi hj
    exact Encodable.encode_injective (le_antisymm
      (le_of_not_gt fun he => hi.2 j he hj.1) (le_of_not_gt fun he => hj.2 i he hi.1))
  · intro X hx
    have ht : ∃ n, ∃ i, X ∈ A i ∧ Encodable.encode i = n := by
      obtain ⟨i,hi⟩ := hx
      exact ⟨_,i,hi,rfl⟩
    obtain ⟨i,hi,he⟩ := Nat.find_spec ht
    exact ⟨i,hi,fun j hj hh => Nat.find_min ht (hj.trans_eq he) ⟨j,hh,rfl⟩⟩

end TetrominoDeposition.Shells.Interior
