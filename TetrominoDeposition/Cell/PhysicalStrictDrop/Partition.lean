/-
Le Chen. Sum over deterministic strip changes by independence at the last cut. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.PartitionRead
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {G : Reader} {t : Time} {v b ζ p l θ δ : ℝ}

/-- Only the current factor uses launches after j*t. All earlier records,
including all deterministic choices of the next change, use launches up to j*t. -/
lemma partition_indep (hm : MarkedClocks α P N M) (hg : Reads G t v b ζ p l)
    (θ : ℝ) (j : ℕ) (z : ℝ) :
    let X := recordOf N (marks ∘ M)
    IndepFun (factor G (j*t) θ z ∘ X) (earlier G t b θ l ζ j z ∘ X) P := by
  have hi := (cut_inputs (cell_inputs hm) (j*t)).1.symm
  refine (hi.comp (factor_meas hg 0 θ z) (earlier_meas hg θ j z)).congr ?_ ?_
  · filter_upwards [search_event hm.1] with ω hw
    simp only [comp_apply,recordOf,factor,hg.future (j*t) z (N ω) _ hw.1]
  · filter_upwards [PhysicalScaleRatio.measurable_N_mono hm] with ω hn
    simp only [comp_apply,recordOf,atCut,earlier,
      fun y => partition_stopped hg θ hn (marks (M ω)) j y le_rfl]

omit [IsProbabilityMeasure P] in
/-- Tonelli for the countable choice of the first change. -/
lemma earlier_bound (hm : MarkedClocks α P N M) (hg : Reads G t v b ζ p l)
    (j : ℕ) (z : ℝ) {K : ℝ≥0∞}
    (h : ∀ y, (∫⁻ ω, partition G t b θ l ζ (N ω, marks (M ω)) j y ∂P) ≤ K) :
    (∫⁻ ω, earlier G t b θ l ζ j z (N ω, marks (M ω)) ∂P) ≤
      (∑' i : ℤ, penalty θ l ζ i) * K := by
  have mf (y : ℝ) : Measurable (fun ω => partition G t b θ l ζ (N ω, marks (M ω)) j y) :=
    (partition_meas hg θ j y).comp (record_meas (cell_inputs hm))
  unfold earlier
  rw [lintegral_tsum (fun i : ℤ =>
    ((mf (z + (1 + ζ * i) * b ^ 2)).const_mul (penalty θ l ζ i)).aemeasurable),
    ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro i
  dsimp only
  rw [lintegral_const_mul _ (mf _)]
  exact mul_le_mul_right (h _) _

lemma partition_bound (hm : MarkedClocks α P N M) (hg : Reads G t v b ζ p l)
    (hL : Loss P N M G θ δ) (j : ℕ) (z : ℝ) :
    (∫⁻ ω, partition G t b θ l ζ (N ω, marks (M ω)) j z ∂P) ≤ rate θ δ l ζ ^ j := by
  induction j generalizing z with
  | zero => simp [partition]
  | succ j ih =>
    let X := recordOf N (marks ∘ M)
    have mX : Measurable X := record_meas (cell_inputs hm)
    have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((factor_meas hg (j*t) θ z).comp mX) ((earlier_meas hg θ j z).comp mX)
      (partition_indep hm hg θ j z)
    rw [pow_succ',rate,mul_assoc]
    exact he.le.trans (mul_le_mul' (hL (j*t) z) (earlier_bound hm hg j z ih))

end TetrominoDeposition.Cell.PhysicalStrictDrop
