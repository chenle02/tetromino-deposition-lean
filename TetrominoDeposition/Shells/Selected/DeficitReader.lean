/-
Le Chen. A local reader for the greatest unpriced score of a finite list. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.Loss
import Mathlib.MeasureTheory.Order.Lattice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Diameter (Region)

lemma deficit_reader {μ : Measure AxisZ} {D : Region} {G : ℤ → AxisZ → ℝ}
    {J : Set ℤ} {w : ℝ} (hJ : Short J w) (hm : ∀ i, Measurable (G i))
    (hl : ∀ i, D.Local (G i)) (hi : ∀ i, Integrable (G i) μ) :
    ∃ Q : AxisZ → ℝ, Measurable Q ∧ D.Local Q ∧ Integrable Q μ ∧
      ∀ X, (∃ j ∈ J, Q X = G j X) ∧ ∀ j ∈ J, G j X ≤ Q X := by
  let F := hJ.2.1.toFinset
  have hf (j : ℤ) : j ∈ F ↔ j ∈ J := Set.Finite.mem_toFinset _
  have hn : F.Nonempty := hJ.1.imp fun i hi => (hf i).mpr hi
  refine ⟨F.sup' hn G,Finset.measurable_sup' hn (fun i _ => hm i),?_,?_,?_⟩
  · intro X Y hX hY he
    rw [Finset.sup'_apply,Finset.sup'_apply]
    exact Finset.sup'_congr hn rfl fun i _ => hl i X Y hX hY he
  · exact Finset.sup'_induction hn G (p := fun f => Integrable f μ)
      (fun _ hx _ hy => hx.sup hy) fun i _ => hi i
  · intro X
    rw [Finset.sup'_apply]
    obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup' hn (fun i => G i X)
    exact ⟨⟨j,(hf j).mp hj,hj'⟩,fun i hi => Finset.le_sup' (fun k => G k X) ((hf i).mpr hi)⟩

end TetrominoDeposition.Shells.Selected
