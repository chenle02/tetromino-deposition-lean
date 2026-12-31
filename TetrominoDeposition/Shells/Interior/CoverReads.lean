/-
Le Chen. A measurable reader for failure of an integer interval cover. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MidReads

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Graphical (test_exists test_forall test_imp test_const)

lemma covered_reads (M : ℕ) (h a t y w d : ℝ) :
    ∃ E, Reads (fun X => ¬ Covered M h (Mid a t y w d X)) E := by
  choose A hA _hl using mid_reads a t y w d
  let B : Set AxisZ := {X | ∃ l : Fin M → ℤ, ∀ i, X ∈ A i →
    ∃ j, (i:ℝ) ∈ Icc (l j : ℝ) (l j+h)}
  have hm : MeasurableSet B := test_exists fun l => test_forall fun i =>
    test_imp (hA i).1 (test_const _)
  refine ⟨Bᶜ,hm.compl,fun X hX => ?_⟩
  simp only [mem_compl_iff,B,mem_ofPred_eq,Covered,fun i => (hA i).2 X hX]

end TetrominoDeposition.Shells.Interior
