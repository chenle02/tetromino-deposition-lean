module

public import TetrominoDeposition.Cell.AtomMass
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Constructions.Cylinders

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

open scoped symmDiff

variable (g : Bins ι) {X : Ω → ClockField} {A C : Set ClockField}

abbrev Sample := Tag × Time

def flatField (x : ClockField) (q : Sample) := x q.1 q.2

lemma cylinder_approx (mx : Measurable X) (ma : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset Sample) (V : Set (J → ℕ)),
      P.real (X ⁻¹' ((flatField ⁻¹' cylinder J V) ∆ A)) < ε := by
  let Y := flatField ∘ X
  have my : Measurable Y := Measurable.of_eval fun q => (mx.eval).eval
  let C := measurableCylinders (fun _ : Sample => ℕ)
  have hr : IsSetRing C := ⟨empty_mem_measurableCylinders _,
    fun _ _ => union_mem_measurableCylinders, fun _ _ => sdiff_mem_measurableCylinders⟩
  have hu : ∃ L : Set (Set (Sample → ℕ)), L.Countable ∧ L ⊆ C ∧ (P.map Y) (⋃₀ L)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  have mc : Measurable (fun y : Sample → ℕ => Function.curry y) :=
    Measurable.of_eval fun p => Measurable.of_eval fun t => measurable_pi_apply (p,t)
  obtain ⟨S,hS,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    hr hu generateFrom_measurableCylinders.symm (mc ma) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨J,V,hV,rfl⟩ := (mem_measurableCylinders S).mp hS
  rw [Measure.map_apply my ((hV.cylinder).symmDiff (mc ma))] at he
  exact ⟨J,V, (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr he
    |>.trans_eq (ENNReal.toReal_ofReal hε.le)⟩

end TetrominoDeposition.Cell
