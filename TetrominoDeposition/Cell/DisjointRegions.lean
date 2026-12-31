module

public import TetrominoDeposition.Cell.BinRecovery

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma region_samples {I : Type} [Fintype I] (h : MarkedClocks α P N B)
    {A : I → Tag → Set Time} (hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p))
    (J : I → Finset Observation) :
    iIndepFun (fun i ω (o : J i) => region (A i) (clocksOf N B ω) o.val) P := by
  obtain ⟨t,idx,h₀,ht,he⟩ := common_grid J
  let R := fun i (y : bins t (A i) → ℕ) (o : J i) => readRegion idx y o.val
  have mr : ∀ i, Measurable (R i) :=
    fun _ => Measurable.of_eval fun o => readRegion_meas idx o.val
  refine ((bin_groups_indep h ht hd).comp R mr).congr ?_
  intro i
  filter_upwards [field_paths h] with ω hω
  funext o
  exact readRegion_eq h₀ ht hω idx o.val (he i _ o.property).1 (he i _ o.property).2

/-- Families of observations need not have countably many possible
time arguments. Only each finite test uses a common grid. -/
theorem regions_independent {I : Type} (h : MarkedClocks α P N B)
    {A : I → Tag → Set Time} (hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p)) :
    iIndepFun (fun i => region (A i) ∘ clocksOf N B) P := by
  refine iIndepFun.iIndepFun_process
    (X := fun i o ω => region (A i) (clocksOf N B ω) o)
    (fun i _ => ((region_meas (A i)).comp (clocks_meas h)).eval) ?_
  intro s J
  exact region_samples h (A := fun i : s => A i.val)
    (fun p i j hij => hd p (Subtype.val_injective.ne hij)) J

end TetrominoDeposition.Cell
