module

public import TetrominoDeposition.Cell.AtomMass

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

variable (g : Bins ι)

lemma Bins.independent (h : MarkedClocks α P N B) :
    iIndepFun (fun i ω => g.counts (clocksOf N B ω) i) P := by
  let A := fun i => oneBin (g.tag i) (g.lo i) (g.hi i)
  have hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p) := by
    intro p i j hij
    by_cases hi : g.tag i = p
    · by_cases hj : g.tag j = p
      · simpa [A,oneBin,hi,hj] using g.apart i j hij (hi.trans hj.symm)
      · simp [A,oneBin,hj]
    · simp [A,oneBin,hi]
  let f := fun i (y : Observation → ℕ) => y (g.tag i,g.lo i,g.hi i)
  have he := (regions_independent h hd).comp f (fun _ => measurable_pi_apply _)
  simpa [Function.comp_def,f,A,oneBin,region,g.le,counts] using he

lemma Bins.modular [Fintype ι] (h : MarkedClocks α P N B) (x y : ι → ℕ) :
    let μ := g.massReal P (clocksOf N B) univ
    μ x * μ y = μ (x ⊓ y) * μ (x ⊔ y) := by
  let Z := fun i ω => g.counts (clocksOf N B ω) i
  have mz : ∀ i, Measurable (Z i) := fun i =>
    (measurable_pi_apply i).comp (g.meas.comp (clocks_meas h))
  have e (z : ι → ℕ) : g.massReal P (clocksOf N B) univ z =
      ∏ i, (P.map (Z i)).real {z i} := by
    rw [g.total]
    have eq := (g.independent h).map_fun_eq_pi_map fun i => (mz i).aemeasurable
    change (P ((fun ω i => Z i ω) ⁻¹' {z})).toReal = _
    rw [← Measure.map_apply (show Measurable (fun ω i => Z i ω) from Measurable.of_eval mz) (measurableSet_singleton z),
        eq,Measure.pi_singleton,ENNReal.toReal_prod]
    rfl
  dsimp only
  rw [e, e, e, e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.inf_apply,Pi.sup_apply]
  rcases _root_.le_total (x i) (y i) with hxy|hyx
  · rw [inf_eq_left.mpr hxy,sup_eq_right.mpr hxy]
  · rw [inf_eq_right.mpr hyx,sup_eq_left.mpr hyx,mul_comm]

end TetrominoDeposition.Cell
