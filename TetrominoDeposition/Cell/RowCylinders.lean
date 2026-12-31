/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.OrthogonalRows
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology symmDiff

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y Z : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j z : ℤ} {W : ℕ}

def packRows (x : Catalogue) (i : ℤ) := wholeRow i x

def unpackRows (y : ℤ → FullRow) : Catalogue :=
  (fun i => (y i).1,fun p => (y p.1).2 p.2)

lemma packRows_meas : Measurable packRows := Measurable.of_eval whole_meas

lemma unpackRows_meas : Measurable unpackRows :=
  (Measurable.of_eval fun _ => measurable_id.eval.fst).prodMk
    (Measurable.of_eval fun _ => measurable_id.eval.snd.eval)

lemma row_cylinder {A : Set Catalogue} (ha : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (J : Finset ℤ) (V : Set (J → FullRow)), MeasurableSet V ∧
      μ ((packRows ⁻¹' cylinder J V) ∆ A) < ε := by
  let C := measurableCylinders (fun _ : ℤ => FullRow)
  have hr : IsSetRing C := ⟨empty_mem_measurableCylinders _,
    fun _ _ => union_mem_measurableCylinders, fun _ _ => sdiff_mem_measurableCylinders⟩
  have hu : ∃ L : Set (Set (ℤ → FullRow)), L.Countable ∧ L ⊆ C ∧
      (μ.map packRows) (⋃₀ L)ᶜ = 0 :=
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨S,hS,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    hr hu generateFrom_measurableCylinders.symm (unpackRows_meas ha) hε
  obtain ⟨J,V,hV,rfl⟩ := (mem_measurableCylinders S).mp hS
  rw [Measure.map_apply packRows_meas (hV.cylinder.symmDiff (unpackRows_meas ha))] at he
  exact ⟨J,V,hV,he⟩

end Chord

end TetrominoDeposition.Cell
