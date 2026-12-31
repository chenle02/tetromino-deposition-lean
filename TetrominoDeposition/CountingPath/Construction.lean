/-
Dropping observations coarsens a grid. The grouped variables have the
product law for the smaller grid, so the count distributions extend.
-/
module

public import TetrominoDeposition.CountingPath.Blocks
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.CountingPath

def block (S T : Grid) (i : ℝ≥0) :=
  if i ∈ S then cells T (prev S i) i else ∅

lemma block_disjoint (S T : Grid) : Pairwise (fun i j => Disjoint (block S T i) (block S T j)) := by
  have aux : ∀ i j, i < j → Disjoint (block S T i) (block S T j) := by
    intro i j hij
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [block, ite_eq_left hi, ite_eq_left hj]
        exact cells_disjoint (prev_ge hi hij)
      · simp [block, hj]
    · simp [block, hi]
  intro i j hij
  exact hij.lt_or_gt.elim (aux i j) fun h => (aux j i h).symm

lemma block_length {S T : Grid} (h : S ⊆ T) (i : ℝ≥0) :
    ∑ j ∈ block S T i, rate T j = rate S i := by
  by_cases hi : i ∈ S
  · simp only [block, rate, ite_eq_left hi]
    apply interval_length T ((prev_mem S i).imp_right (fun hm => h hm)) (h hi)
    exact Finset.sup_le fun _ hu => (Finset.mem_filter.mp hu).2.le
  · simp [block, rate, hi]

def group (S T : Grid) (x : Record) (i : ℝ≥0) := total (block S T i) x

lemma measurable_group (S T : Grid) : Measurable (group S T) :=
  Measurable.of_eval fun i => measurable_total (block S T i)

lemma group_law {S T : Grid} (h : S ⊆ T) : HasLaw (group S T) (noise S) (noise T) := by
  refine iIndepFun.hasLaw_infinitePi (μ := fun i => poissonMeasure (rate S i))
    (fun i => ?_) (blocks_indep T _ (block_disjoint S T)) (measurable_group S T).aemeasurable
  rw [← block_length h i]
  exact total_law T _

lemma count_group (S T : Grid) (x : Record) {t : ℝ≥0} (ht : t ∈ S) :
    count S (group S T x) t = count T x t := by
  refine telescope S (count T x) (group S T x) (count_zero _ _) ?_ _ (.inr ht)
  intro i hi hp
  simp only [group, block, ite_eq_left hi, count, total]
  exact sum_split T x (prev_lt S hp).le

def observe (T : Grid) (x : Record) : T → ℕ := fun i => count T x i

lemma measurable_observe (T : Grid) : Measurable (observe T) :=
  Measurable.of_eval fun i => measurable_total (cells T 0 i)

def gridLaw (T : Grid) := (noise T).map (observe T)

instance (T : Grid) : IsProbabilityMeasure (gridLaw T) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_observe T).aemeasurable).mpr inferInstance

theorem consistent : IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 => ℕ) gridLaw := by
  intro T S h
  unfold gridLaw
  rw [← (group_law h).map_eq, Measure.map_map (measurable_observe S) (measurable_group S T),
    Measure.map_map (Finset.measurable_restrict₂ (X := fun _ => ℕ) h) (measurable_observe T)]
  exact congrArg (fun f => (noise T).map f) (funext fun x =>
    funext fun i => count_group S T x i.property)

/-- The coordinate process has the requested finite-dimensional laws.
Path regularity will be obtained by a measurable modification. -/
def raw : Measure Record := projectiveLimit gridLaw consistent

instance : IsProbabilityMeasure raw := by
  unfold raw
  infer_instance

lemma raw_map (T : Grid) :
    raw.map (fun x : Record => fun i : T => x i) = (noise T).map (observe T) :=
  isProjectiveLimit_projectiveLimit consistent T

end TetrominoDeposition.CountingPath
