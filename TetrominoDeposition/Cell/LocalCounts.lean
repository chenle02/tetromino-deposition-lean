/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.LaunchGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

def patternOn (K : Finset ℤ) (a : Time) (g : ℤ → ℕ) : Set Counts :=
  ⋂ i ∈ K, {n | n i a = g i}

def quietSet (K : Finset ℤ) (a : Time) : Set Catalogue :=
  Prod.fst ⁻¹' patternOn K a 0

def spikeCount (i j : ℤ) := if i = j then (1:ℕ) else 0

def singleSet (K : Finset ℤ) (a : Time) (p : Tag) : Set Catalogue :=
  (Prod.fst ⁻¹' patternOn K a (spikeCount p.1)) ∩ {v | v.2 (p.1,0) = cell p.2}

lemma pattern_iff {n : Counts} {a : Time} {g : ℤ → ℕ} :
    n ∈ patternOn K a g ↔ ∀ i ∈ K, n i a = g i := by simp [patternOn]

lemma pattern_meas (K : Finset ℤ) (a : Time) (g : ℤ → ℕ) :
    MeasurableSet (patternOn K a g) := by
  apply MeasurableSet.biInter K.countable_toSet
  exact fun i _ => (show Measurable (fun n : Counts => n i a) by fun_prop)
    (measurableSet_singleton _)

lemma quiet_meas (K : Finset ℤ) (a : Time) : MeasurableSet (quietSet K a) :=
  (pattern_meas _ _ _).preimage measurable_fst

lemma single_meas (K : Finset ℤ) (a : Time) (p : Tag) :
    MeasurableSet (singleSet K a p) :=
  ((pattern_meas _ _ _).preimage measurable_fst).inter
    ((show Measurable (fun v : Catalogue => v.2 (p.1,0)) by fun_prop)
      (measurableSet_singleton _))

omit [IsProbabilityMeasure P] in
lemma pattern_measure (h : Clocks P N) (K : Finset ℤ) (a : Time) (g : ℤ → ℕ) :
    P.real (N ⁻¹' patternOn K a g) = ∏ i ∈ K, (poissonMeasure a).real {g i} := by
  let Y := fun i ω => N ω i a
  have hi : iIndepFun Y P := h.2.2.1.comp (fun _ v => v a) (fun _ => measurable_pi_apply a)
  have eq : P (N ⁻¹' patternOn K a g) = ∏ i ∈ K, P (Y i ⁻¹' {g i}) := by
    simp only [patternOn,preimage_iInter]
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi K
      (sets:=fun i => {g i}) fun _ _ => measurableSet_singleton _
  rw [measureReal_def,eq,ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have my : Measurable (Y i) := h.1.eval.eval
  rw [← Measure.map_apply my (measurableSet_singleton _),show P.map (Y i) =
    poissonMeasure a from total_law h i a]
  rfl

end TetrominoDeposition.Cell
